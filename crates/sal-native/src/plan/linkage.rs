#![forbid(unsafe_code)]
//! Native symbol policy, recursion-guard budget, callable index, and MIR recursion analysis
//! shared across Cranelift (JIT/AOT) and LLVM object backends.

use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirStmt};
use std::collections::{BTreeMap, BTreeSet};

/// Stack bytes AOT/LLVM recursion may use below the first guarded frame of a thread (half of an
/// 8 MiB main-thread stack, so 10k-deep `Own` list recursion still fits).
pub(crate) const SAL_NATIVE_STACK_BUDGET: i64 = 4 << 20;

/// O(log N) lookup table of a `SAL-MIR` module's functions and externs, shared across
/// Cranelift, LLVM, and range-analysis passes to avoid repeated O(N) scans.
pub(crate) struct CallableIndex<'a> {
    pub(crate) fns: BTreeMap<&'a str, &'a MirFunction>,
    pub(crate) externs: BTreeMap<&'a str, &'a MirExtern>,
}

impl<'a> CallableIndex<'a> {
    #[must_use]
    pub(crate) fn new(mir: &'a MirModule) -> Self {
        Self {
            fns: mir.functions.iter().map(|f| (f.name.as_str(), f)).collect(),
            externs: mir.externs.iter().map(|x| (x.name.as_str(), x)).collect(),
        }
    }
}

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
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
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
/// each one a stack guard (`jit/stack_guard.rs`). Computed in O(V + E) via iterative Tarjan SCC.
#[must_use]
pub(crate) fn mir_recursive_fns(mir: &MirModule) -> BTreeSet<String> {
    let n = mir.functions.len();
    let id_of: BTreeMap<&str, usize> =
        mir.functions.iter().enumerate().map(|(i, f)| (f.name.as_str(), i)).collect();
    let adj_and_self: Vec<(Vec<usize>, bool)> =
        sal_core::parallel::par_map(&mir.functions, 64, |f| {
            let mut callees = BTreeSet::new();
            collect_stmt_callees(&f.body, &mut callees);
            let self_id = id_of.get(f.name.as_str()).copied();
            let mut self_loop = false;
            let mut edges = Vec::with_capacity(callees.len());
            for callee in callees {
                if let Some(&target) = id_of.get(callee) {
                    if self_id == Some(target) {
                        self_loop = true;
                    }
                    edges.push(target);
                }
            }
            (edges, self_loop)
        });
    let mut index = vec![0u32; n];
    let mut lowlink = vec![0u32; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::with_capacity(n.min(256));
    let mut call_stack: Vec<(usize, usize)> = Vec::with_capacity(n.min(256));
    let mut next_idx = 0u32;
    let mut recursive = BTreeSet::new();
    for start in 0..n {
        if index.get(start).copied().unwrap_or(1) != 0 {
            continue;
        }
        next_idx = next_idx.saturating_add(1);
        if let Some(slot) = index.get_mut(start) { *slot = next_idx; }
        if let Some(slot) = lowlink.get_mut(start) { *slot = next_idx; }
        if let Some(slot) = on_stack.get_mut(start) { *slot = true; }
        tarjan_stack.push(start);
        call_stack.push((start, 0));
        while let Some(&(v, edge_idx)) = call_stack.last() {
            let next_target = adj_and_self.get(v).and_then(|(e, _)| e.get(edge_idx)).copied();
            if let Some(w) = next_target {
                if let Some(top) = call_stack.last_mut() {
                    top.1 += 1;
                }
                if index.get(w).copied().unwrap_or(1) == 0 {
                    next_idx = next_idx.saturating_add(1);
                    if let Some(slot) = index.get_mut(w) { *slot = next_idx; }
                    if let Some(slot) = lowlink.get_mut(w) { *slot = next_idx; }
                    if let Some(slot) = on_stack.get_mut(w) { *slot = true; }
                    tarjan_stack.push(w);
                    call_stack.push((w, 0));
                } else if on_stack.get(w).copied().unwrap_or(false) {
                    let w_idx = index.get(w).copied().unwrap_or(u32::MAX);
                    if let Some(v_low) = lowlink.get_mut(v) {
                        *v_low = (*v_low).min(w_idx);
                    }
                }
            } else {
                call_stack.pop();
                let v_low = lowlink.get(v).copied().unwrap_or(u32::MAX);
                if let Some(&(parent, _)) = call_stack.last()
                    && let Some(p_low) = lowlink.get_mut(parent)
                {
                    *p_low = (*p_low).min(v_low);
                }
                if v_low == index.get(v).copied().unwrap_or(0) {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        if let Some(slot) = on_stack.get_mut(w) { *slot = false; }
                        scc.push(w);
                        if w == v {
                            break;
                        }
                    }
                    let is_rec = scc.len() > 1
                        || adj_and_self.get(v).is_some_and(|&(_, self_loop)| self_loop);
                    if is_rec {
                        for member in scc {
                            if let Some(f) = mir.functions.get(member) {
                                recursive.insert(f.name.clone());
                            }
                        }
                    }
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
