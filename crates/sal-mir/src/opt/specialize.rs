//! Wave 4D: bounded constant / policy specialization of internal callees.
//!
//! One walk over every call of the module finds the calls of an *internal* callee (never an
//! exported entry, whose ABI stays exactly as declared) of at most [`MAX_SPEC_STMTS`] statements
//! that pass literal constants (`Bool`, `Int*`, unit-only `choice` tags) to read-only by-value
//! parameters. Each distinct constant set of a callee (at most [`MAX_SPEC_CLONES`]) gets one
//! internal clone `f$specN` without those parameters, its body substituted and folded so the
//! dead policy / compat branches disappear ([`super::spec_body`]); those calls are redirected
//! to the clone and drop the literal arguments (literals have no effect, so evaluation order,
//! traps and effects are unchanged). An internal callee no call reaches any more is removed.
//!
//! The pass is fail-closed: it first runs on a scratch copy of the module, and applies to the
//! real module only when the scratch result passes `verify_mir_native`; otherwise it changes
//! nothing. Callees and callers holding `Secret<T>` values are never touched.
//!
//! **`--proofs` alignment.** Certified nodes ([`ProvedNodes`]) are keyed by `SiteNode` address.
//! A callee holding any certified node is never specialized: its clone's fresh body could carry
//! no certificate and would re-check what the proofs elided, so proof-driven elision always wins.
//! The pass never moves a node of an existing body except the top-level arguments of a
//! redirected call (rebuilt without the literals): their certified keys are re-keyed to the new
//! addresses. The keys of a removed callee are purged (defense in depth: an uncertified callee
//! has none), so no stale address can ever certify a later node.

use super::spec_body::{read_only_param, specialize_body};
use super::{MAX_SPEC_CLONES, MAX_SPEC_STMTS, SpecConst, spec_param_type, within_stmt_budget};
use crate::elide::ProvedNodes;
use crate::mir::refs::{expr_children, expr_children_mut, for_each_stmt, stmt_parts, stmt_parts_mut};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFnOrigin, MirFunction, MirLinkage, MirModule, MirStmt, MirType, SiteKind, SiteNode, verify_mir_native};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};

/// What [`specialize_constants`] did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpecReport {
    /// `(clone, original)` for every specialized clone added.
    pub clones: Vec<(String, String)>,
    /// Calls redirected to a clone.
    pub redirected: usize,
    /// Internal callees removed because every call now reaches a clone.
    pub removed: Vec<String>,
    /// Why nothing was applied (the scratch result failed verification).
    pub note: Option<String>,
}

/// One clone to build: the callee index and its constant `(parameter position, value)` set.
#[derive(Debug, Clone)]
struct CloneSpec {
    callee: usize,
    name: String,
    consts: Vec<(usize, SpecConst)>,
}

/// The clone each call (in walk order) is redirected to, and the clones.
#[derive(Debug, Default)]
struct Plan {
    sites: Vec<Option<usize>>,
    clones: Vec<CloneSpec>,
}

/// An eligible internal callee: its index, arity, and specializable `(position, type)` params.
struct Cand {
    idx: usize,
    arity: usize,
    params: Vec<(usize, MirType)>,
}

// @sace-calls node_addrs
/// `true` when some statement or expression of `body` is a certified node.
fn holds_certified(body: &[MirStmt], certified: &BTreeSet<usize>) -> bool {
    if certified.is_empty() {
        return false;
    }
    let mut addrs = BTreeSet::new();
    node_addrs(body, &mut addrs);
    addrs.iter().any(|a| certified.contains(a))
}

// @sace-calls within_stmt_budget
// @sace-calls spec_param_type
// @sace-calls read_only_param
// @sace-calls holds_certified
/// Every eligible internal callee (see the module docs), by name. `certified` holds the
/// addresses of the certified nodes of a `--proofs` build (empty otherwise).
fn candidates(mir: &MirModule, certified: &BTreeSet<usize>) -> BTreeMap<String, Cand> {
    let mut out = BTreeMap::new();
    for (idx, f) in mir.functions.iter().enumerate() {
        if f.linkage != MirLinkage::Internal
            || mir.scrubs.fns.contains_key(&f.name)
            || !within_stmt_budget(&f.body, MAX_SPEC_STMTS)
            || holds_certified(&f.body, certified)
        {
            continue;
        }
        let params: Vec<(usize, MirType)> = f
            .params
            .iter()
            .enumerate()
            .filter(|(_, p)| p.mode == ParamMode::Read && spec_param_type(&p.ty, mir) && read_only_param(&f.body, &p.name))
            .map(|(i, p)| (i, p.ty.clone()))
            .collect();
        if !params.is_empty() {
            out.insert(f.name.clone(), Cand { idx, arity: f.params.len(), params });
        }
    }
    out
}

// @sace-calls expr_children_mut
fn visit_expr(e: &mut MirExpr, visit: &mut dyn FnMut(&mut MirExpr)) {
    if matches!(e.kind, MirExprKind::Call { .. }) {
        visit(e);
    }
    for c in expr_children_mut(e) {
        visit_expr(c, visit);
    }
}

// @sace-calls stmt_parts_mut
// @sace-calls visit_expr
/// Visit every call expression of `body` in one fixed pre-order.
fn visit_calls(body: &mut [MirStmt], visit: &mut dyn FnMut(&mut MirExpr)) {
    for stmt in body {
        let (exprs, bodies) = stmt_parts_mut(stmt);
        for e in exprs {
            visit_expr(e, visit);
        }
        for b in bodies {
            visit_calls(b, visit);
        }
    }
}

/// The constant `(position, value)` set `args` pass to `cand`'s specializable parameters.
fn const_args(cand: &Cand, args: &[MirArg]) -> Vec<(usize, SpecConst)> {
    if args.len() != cand.arity {
        return Vec::new();
    }
    cand.params
        .iter()
        .filter_map(|(i, ty)| match args.get(*i) {
            Some(MirArg::Value(v)) => SpecConst::of(v, ty).map(|c| (*i, c)),
            _ => None,
        })
        .collect()
}

// @sace-calls candidates
// @sace-calls visit_calls
// @sace-calls const_args
/// Decide, for every call in walk order, which clone (if any) it is redirected to. Reads only.
fn plan(mir: &mut MirModule, proved: Option<&ProvedNodes>) -> Plan {
    let certified: BTreeSet<usize> = proved.map(|p| p.keys().map(|(n, _)| n.addr).collect()).unwrap_or_default();
    let cands = candidates(mir, &certified);
    let mut plan = Plan::default();
    if cands.is_empty() {
        return plan;
    }
    let taken: BTreeSet<String> = mir.functions.iter().map(|f| f.name.clone()).collect();
    let secret = &mir.scrubs.fns;
    let mut keyed: BTreeMap<(usize, Vec<(usize, SpecConst)>), usize> = BTreeMap::new();
    let mut per_callee: BTreeMap<usize, usize> = BTreeMap::new();
    for f in &mut mir.functions {
        let secret_caller = secret.contains_key(&f.name);
        visit_calls(&mut f.body, &mut |e| {
            let MirExprKind::Call { callee, args } = &e.kind else { return };
            let chosen = cands.get(callee).filter(|_| !secret_caller).and_then(|cand| {
                let key = (cand.idx, const_args(cand, args));
                if key.1.is_empty() {
                    return None;
                }
                if let Some(&k) = keyed.get(&key) {
                    return Some(k);
                }
                let n = per_callee.entry(cand.idx).or_default();
                let name = format!("{callee}$spec{n}");
                if *n >= MAX_SPEC_CLONES || taken.contains(&name) {
                    return None;
                }
                *n += 1;
                plan.clones.push(CloneSpec { callee: cand.idx, name, consts: key.1.clone() });
                keyed.insert(key, plan.clones.len() - 1);
                Some(plan.clones.len() - 1)
            });
            plan.sites.push(chosen);
        });
    }
    plan
}

fn arg_addr(a: &MirArg) -> Option<usize> {
    match a {
        MirArg::Value(v) => Some(std::ptr::from_ref::<MirExpr>(v).addr()),
        MirArg::Place(_) => None,
    }
}

/// Move every certified key of expression address `from` to `to` (`None`: drop them).
fn rekey(proved: &mut ProvedNodes, from: usize, to: Option<usize>) {
    let node = SiteNode { addr: from, stmt: false };
    let keys: Vec<(SiteNode, SiteKind)> = proved.range((node, SiteKind::AddOverflow)..).take_while(|((n, _), _)| *n == node).map(|(k, _)| *k).collect();
    for (n, kind) in keys {
        if let (Some(trust), Some(addr)) = (proved.remove(&(n, kind)), to) {
            proved.insert((SiteNode { addr, stmt: false }, kind), trust);
        }
    }
}

// @sace-calls arg_addr
// @sace-calls rekey
/// Redirect call `e` to `spec`, dropping its literal arguments; the kept top-level arguments
/// move to a new buffer, so their certified keys (if any) follow them.
fn redirect(e: &mut MirExpr, spec: &CloneSpec, proved: Option<&mut ProvedNodes>) {
    let MirExprKind::Call { callee, args } = &mut e.kind else { return };
    callee.clone_from(&spec.name);
    let dropped: BTreeSet<usize> = spec.consts.iter().map(|(i, _)| *i).collect();
    // Addresses in the old buffer, taken before any argument moves out of it.
    let froms: Vec<Option<usize>> = args.iter().map(arg_addr).collect();
    let old = std::mem::take(args);
    let mut moved: Vec<(Option<usize>, Option<usize>)> = Vec::with_capacity(old.len());
    let mut kept = Vec::with_capacity(old.len().saturating_sub(dropped.len()));
    for ((i, a), from) in old.into_iter().enumerate().zip(froms) {
        if dropped.contains(&i) {
            moved.push((from, None));
        } else {
            moved.push((from, Some(kept.len())));
            kept.push(a);
        }
    }
    *args = kept;
    if let Some(proved) = proved {
        for (from, at) in moved {
            if let Some(from) = from {
                rekey(proved, from, at.and_then(|j| args.get(j)).and_then(arg_addr));
            }
        }
    }
}

// @sace-calls specialize_body
/// The clone `spec` of its callee: the constant parameters removed, their reads substituted.
fn build_clone(mir: &MirModule, spec: &CloneSpec) -> Option<MirFunction> {
    let g = mir.functions.get(spec.callee)?;
    let mut consts = BTreeMap::new();
    for (i, c) in &spec.consts {
        let p = g.params.get(*i)?;
        consts.insert(p.name.clone(), c.literal(&p.ty));
    }
    let params = g.params.iter().enumerate().filter(|(i, _)| !spec.consts.iter().any(|(j, _)| j == i)).map(|(_, p)| p.clone()).collect();
    Some(MirFunction {
        name: spec.name.clone(),
        params,
        ret: g.ret.clone(),
        pure: g.pure,
        body: specialize_body(&g.body, &consts),
        dec_frame: g.dec_frame,
        keep_decimals: g.keep_decimals.clone(),
        origin: MirFnOrigin::Synth,
        linkage: MirLinkage::Internal,
    })
}

// @sace-calls for_each_stmt
// @sace-calls stmt_parts
// @sace-calls expr_children
/// Address of every statement and expression node of `body`.
fn node_addrs(body: &[MirStmt], out: &mut BTreeSet<usize>) {
    fn expr(e: &MirExpr, out: &mut BTreeSet<usize>) {
        out.insert(std::ptr::from_ref(e).addr());
        for c in expr_children(e) {
            expr(c, out);
        }
    }
    for_each_stmt(body, &mut |s| {
        out.insert(std::ptr::from_ref(s).addr());
        for e in stmt_parts(s).0 {
            expr(e, out);
        }
    });
}

// @sace-calls visit_calls
// @sace-calls node_addrs
/// Remove the specialized internal callees no call reaches any more (purging their certified
/// keys first, so no freed address can certify a later node).
fn remove_dead(mir: &mut MirModule, plan: &Plan, proved: Option<&mut ProvedNodes>) -> Vec<String> {
    let mut called = BTreeSet::new();
    for f in &mut mir.functions {
        visit_calls(&mut f.body, &mut |e| {
            if let MirExprKind::Call { callee, .. } = &e.kind {
                called.insert(callee.clone());
            }
        });
    }
    let dead: BTreeSet<usize> = plan.clones.iter().map(|c| c.callee).filter(|&i| mir.functions.get(i).is_some_and(|f| f.linkage == MirLinkage::Internal && !called.contains(&f.name))).collect();
    if let Some(proved) = proved {
        let mut addrs = BTreeSet::new();
        for f in dead.iter().filter_map(|&i| mir.functions.get(i)) {
            node_addrs(&f.body, &mut addrs);
        }
        proved.retain(|(n, _), _| !addrs.contains(&n.addr));
    }
    let names: Vec<String> = dead.iter().filter_map(|&i| mir.functions.get(i)).map(|f| f.name.clone()).collect();
    let mut idx = 0usize;
    mir.functions.retain(|_| {
        idx += 1;
        !dead.contains(&(idx - 1))
    });
    names
}

// @sace-calls visit_calls
// @sace-calls redirect
// @sace-calls build_clone
// @sace-calls remove_dead
/// Apply `plan` (made on a module identical to `mir`): redirect, add the clones, drop the dead.
fn apply(mir: &mut MirModule, plan: &Plan, mut proved: Option<&mut ProvedNodes>) -> SpecReport {
    let mut report = SpecReport::default();
    let mut site = 0usize;
    for f in &mut mir.functions {
        visit_calls(&mut f.body, &mut |e| {
            let spec = plan.sites.get(site).copied().flatten().and_then(|k| plan.clones.get(k));
            site += 1;
            if let Some(spec) = spec {
                redirect(e, spec, proved.as_deref_mut());
                report.redirected += 1;
            }
        });
    }
    let mut clones = Vec::with_capacity(plan.clones.len());
    for spec in &plan.clones {
        if let Some(clone) = build_clone(mir, spec) {
            if let Some(g) = mir.functions.get(spec.callee) {
                report.clones.push((clone.name.clone(), g.name.clone()));
            }
            clones.push(clone);
        }
    }
    mir.functions.extend(clones);
    report.removed = remove_dead(mir, plan, proved);
    report
}

// @sace-calls plan
// @sace-calls apply
// @sace-calls verify_mir_native
/// Specialize every eligible internal callee on its literal constant arguments (see the module
/// docs). `proved` (the certified nodes of a `--proofs` build) is kept aligned with `mir`, and
/// no callee holding one of them is specialized. Changes nothing when no call qualifies or the
/// specialized module fails verification.
pub fn specialize_constants(mir: &mut MirModule, proved: Option<&mut ProvedNodes>) -> SpecReport {
    let plan = plan(mir, proved.as_deref());
    if plan.clones.is_empty() {
        return SpecReport::default();
    }
    let mut scratch = mir.clone();
    apply(&mut scratch, &plan, None);
    if let Err(e) = verify_mir_native(&scratch) {
        return SpecReport { note: Some(e.to_string()), ..SpecReport::default() };
    }
    drop(scratch);
    apply(mir, &plan, proved)
}
