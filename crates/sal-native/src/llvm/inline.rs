//! Which `internal` helpers the LLVM backend marks `alwaysinline`.
//!
//! * `-O3`: loop-carrying helpers with at most [`LL_INLINE_MAX_SITES`] call sites, so each
//!   loop is specialized to its caller's arguments (see [`ll_inline_loops`]).
//! * `-Oz`: tiny loop-free helpers (at most [`LL_OZ_INLINE_NODES`] MIR nodes). `minsize`
//!   all but disables LLVM's inliner, and SAL passes every aggregate by pointer, so an
//!   un-inlined two-line accessor (`stampAtMost(a, b)`, `flagAt(flags, i)`) costs its caller
//!   a stack temporary, stores, a call and a reload: more bytes than its own body. On the
//!   worth-signal kernel this made `--size` larger than `--release` (see
//!   `docs/explanation/SAFETY_DRIVES_SPEED.md`).
//!
//! Only `internal` helpers that cannot reach themselves through calls qualify, so exported
//! entry points stay callable and recursion never inlines. Inlining never changes behaviour.
//!
//! Force-inlining is also capped by *effective* size: a helper's own MIR nodes plus, per call
//! site, the effective size of every force-inlined callee. Without the cap a chain of loop
//! helpers that each call the next one up to four times multiplies into `4^depth` copies (a
//! 50x larger `-O3` object than `-Oz`); with it, `alwaysinline` stays on helpers whose
//! fully inlined body is at most [`LL_INLINE_EFF_MAX`] nodes and LLVM's own cost model
//! decides the rest.

use super::LlvmOptLevel;
use super::range::{Touch, range_visit_stmts};
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirStmt};
use std::collections::{BTreeMap, BTreeSet};

/// Most call sites (in MIR, before LLVM duplicates any) an `internal` loop helper may have and
/// still be force-inlined at `-O3`. Two covers a kernel loop shared by a hot entry and one
/// adapter or oracle (`benchSignalHotLoop` + `oracleCone` both calling `extendCone`), which
/// otherwise fell off LLVM's single-call-site bonus; four covers `extendCone`'s four sites
/// (two in its oracle, the hot loop, and the cone bench) and still bounds the code growth.
const LL_INLINE_MAX_SITES: usize = 4;

/// Largest loop-free `internal` helper (MIR statements plus expression nodes) force-inlined at
/// `-Oz`: about one field comparison or flag test, which its call sequence outweighs.
const LL_OZ_INLINE_NODES: usize = 24;

/// Largest effective size (own nodes plus force-inlined callees, per call site) of a
/// force-inlined helper.
const LL_INLINE_EFF_MAX: usize = 512;

/// Call sites per callee and the callees of each function, in MIR.
pub(super) struct LlCallGraph<'m> {
    pub(super) sites: BTreeMap<&'m str, usize>,
    edges: BTreeMap<&'m str, BTreeSet<&'m str>>,
    /// Call sites per `(caller, callee)` pair.
    pairs: BTreeMap<(&'m str, &'m str), usize>,
    /// MIR statements plus expression nodes per function.
    pub(super) nodes: BTreeMap<&'m str, usize>,
}

// @sace-calls range_visit_stmts
// @sace-calls ll_count_stmts
/// MIR is already post-elision (including requires-free clones). Count the actual
/// remaining checks: body certificates suppress traps, not their operands.
pub(super) fn ll_call_graph(mir: &MirModule) -> LlCallGraph<'_> {
    let mut graph = LlCallGraph { sites: BTreeMap::new(), edges: BTreeMap::new(), pairs: BTreeMap::new(), nodes: BTreeMap::new() };
    for f in &mir.functions {
        let mut nodes = ll_count_stmts(&f.body);
        range_visit_stmts(&f.body, &mut |t| {
            if let Touch::Read(e) = t {
                nodes += 1;
                if let MirExpr { kind: MirExprKind::Call { callee, .. }, .. } = e {
                    *graph.sites.entry(callee.as_str()).or_default() += 1;
                    *graph.pairs.entry((f.name.as_str(), callee.as_str())).or_default() += 1;
                    graph.edges.entry(f.name.as_str()).or_default().insert(callee.as_str());
                }
            }
        });
        graph.nodes.insert(f.name.as_str(), nodes);
    }
    graph
}

/// Statements in `stmts`, nested bodies included.
fn ll_count_stmts(stmts: &[MirStmt]) -> usize {
    stmts
        .iter()
        .map(|s| {
            1 + match s {
                MirStmt::If { then_body, else_body, .. } => ll_count_stmts(then_body) + ll_count_stmts(else_body),
                MirStmt::Match { arms, .. } => arms.iter().map(|a| ll_count_stmts(&a.body)).sum(),
                MirStmt::ForRange { body, .. } | MirStmt::While { body, .. } => ll_count_stmts(body),
                _ => 0,
            }
        })
        .sum()
}

impl LlCallGraph<'_> {
    /// `root` can call itself through some chain of calls.
    pub(super) fn reaches_itself(&self, root: &str) -> bool {
        let (mut seen, mut stack) = (BTreeSet::new(), vec![root]);
        while let Some(at) = stack.pop() {
            for &next in self.edges.get(at).into_iter().flatten() {
                if next == root {
                    return true;
                }
                if seen.insert(next) {
                    stack.push(next);
                }
            }
        }
        false
    }
}

// @sace-calls ll_call_graph
// @sace-calls reaches_itself
/// Functions that can call themselves through some chain of calls: the LLVM and Cranelift
/// backends give each one a stack guard (`llvm/linkage.rs`, `jit/stack_guard.rs`).
pub(crate) fn mir_recursive_fns(mir: &MirModule) -> BTreeSet<String> {
    let graph = ll_call_graph(mir);
    mir.functions.iter().map(|f| f.name.as_str()).filter(|n| graph.reaches_itself(n)).map(str::to_string).collect()
}

/// Effective size of force-inline candidate `f` (memoized), or `None` when it exceeds
/// [`LL_INLINE_EFF_MAX`] and is dropped. Candidates never reach themselves, so the walk ends.
fn ll_inline_eff<'m>(graph: &LlCallGraph<'m>, cands: &BTreeSet<&'m str>, f: &'m str, memo: &mut BTreeMap<&'m str, Option<usize>>) -> Option<usize> {
    if let Some(&known) = memo.get(f) {
        return known;
    }
    let mut size = graph.nodes.get(f).copied().unwrap_or(usize::MAX);
    let callees: Vec<(&'m str, usize)> = graph.pairs.range((f, "")..).take_while(|((caller, _), _)| *caller == f).map(|(&(_, callee), &n)| (callee, n)).collect();
    for (callee, sites) in callees {
        if cands.contains(callee) && let Some(eff) = ll_inline_eff(graph, cands, callee, memo) {
            size = size.saturating_add(sites.saturating_mul(eff));
        }
    }
    let kept = (size <= LL_INLINE_EFF_MAX).then_some(size);
    memo.insert(f, kept);
    kept
}

/// `true` if `stmts` contain a `for` or `while` loop at any depth.
fn ll_has_loop(stmts: &[MirStmt]) -> bool {
    stmts.iter().any(|s| match s {
        MirStmt::ForRange { .. } | MirStmt::While { .. } => true,
        MirStmt::If { then_body, else_body, .. } => ll_has_loop(then_body) || ll_has_loop(else_body),
        MirStmt::Match { arms, .. } => arms.iter().any(|a| ll_has_loop(&a.body)),
        _ => false,
    })
}

// @sace-calls ll_has_loop
// @sace-calls reaches_itself
// @sace-calls ll_inline_eff
/// The `alwaysinline` helpers for `opt`, including private bodies behind public wrappers.
pub(super) fn ll_force_inline<'m>(graph: &LlCallGraph<'m>, mir: &'m MirModule, opt: LlvmOptLevel, is_internal_or_body: &dyn Fn(&str) -> bool) -> BTreeSet<String> {
    const LL_O3_TINY_LEAF_NODES: usize = 64;
    const LL_O3_LEAF_INLINE_NODES: usize = 180;
    const LL_O3_LEAF_MAX_SITES: usize = 8;
    let cands: BTreeSet<&'m str> = mir.functions
        .iter()
        .filter(|f| is_internal_or_body(&f.name))
        .filter(|f| {
            let calls = graph.sites.get(f.name.as_str()).copied().unwrap_or(0);
            let size = graph.nodes.get(f.name.as_str()).copied().unwrap_or(usize::MAX);
            match opt {
                // Loop helpers specialize to their callers ([`LL_INLINE_MAX_SITES`]): LLVM
                // grants a lone call site its single-call-site bonus, but a second export (or
                // `range_loop` versioning duplicating the caller's loop) leaves the simplified
                // loop too costly to inline anywhere: the multi-export cliff.
                LlvmOptLevel::O3 if ll_has_loop(&f.body) => (1..=LL_INLINE_MAX_SITES).contains(&calls),
                // Pointer arguments and cold traps inflate LLVM's cost even for tiny accessors.
                LlvmOptLevel::O3 => calls >= 1 && (size <= LL_O3_TINY_LEAF_NODES
                    || (size <= LL_O3_LEAF_INLINE_NODES && calls <= LL_O3_LEAF_MAX_SITES)),
                LlvmOptLevel::Oz => calls >= 1 && size <= LL_OZ_INLINE_NODES && !ll_has_loop(&f.body),
            }
        })
        .map(|f| f.name.as_str())
        .filter(|n| !graph.reaches_itself(n))
        .collect();
    let mut memo = BTreeMap::new();
    cands.iter().filter(|&&n| ll_inline_eff(graph, &cands, n, &mut memo).is_some()).map(|n| (*n).to_string()).collect()
}
