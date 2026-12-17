//! Wave 4D certified pure loop fusion (`sal build --release` / `--size` with `--proofs`).
//!
//! Two adjacent `ForRange` loops of an `effects none` function, where the first (producer)
//! fills a local `Array<T, N>` of plain scalars at its own index and the second (consumer)
//! reads it only at its own index, become one loop: the producer's `arraySet(edit arr, i, v)`
//! becomes `let fuse.N = v`, every consumer `arrayGet(arr, i)` becomes `fuse.N`, and the array's
//! `Let` is deleted. Only scalar-literal `Let`s may sit between the loops (they are hoisted
//! above the fused loop).
//!
//! Interleaving the two loops is unobservable only when neither can fault, so the pass is
//! fail-closed and runs after [`crate::elide::link_proved`]: it fuses nothing unless
//!
//! * both loops share structurally identical bounds (an integer literal or a local the producer
//!   never writes) and loop-variable types;
//! * every obligation site of both loops (bounds, bodies, the `arraySet` and `arrayGet` checks)
//!   is a certified node of [`ProofLink::nodes`], and every call is to a proved-total function
//!   ([`ProofLink::is_total`]), so neither loop can trap and trap order can never change;
//! * neither loop contains `while`, `break`, `continue`, `return`, `Drop`, a runtime builtin, a
//!   view, or any `Slice` / `StrSlice` value (which could alias an array);
//! * the producer writes the array exactly once per iteration, at the top level of its body, at
//!   exactly its own loop variable, and the consumer only reads it at exactly its own loop
//!   variable (`arr[i + 1]`, a consumer write or any other mention anywhere in the function,
//!   including after the consumer, blocks fusion);
//! * the loops are independent: neither mentions a local the other writes or declares.
//!
//! Certified nodes are keyed by address, so a fused function's [`ProofLink::nodes`] are
//! re-keyed onto the rewritten body by site order (the only deleted sites are the array's
//! bounds checks), failing closed (the function is left untouched) on any mismatch.
//! `sal check`, `sal run` and plain dev builds never call this pass.

#![forbid(unsafe_code)]

#[path = "fuse/scan.rs"]
mod scan;

use crate::elide::ProofLink;
use crate::mir::refs::{LocalNames, expr_children_mut, stmt_parts_mut};
use crate::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, obligation_site_nodes};
use scan::{FusePlan, plan_fusion};

/// Most fusions applied to one function (a pipeline of `MAX_ROUNDS + 1` loops fuses fully).
const MAX_ROUNDS: usize = 16;

/// What [`fuse_proved_loops`] did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FuseReport {
    /// `"<fn>: fused `<array>`"` for every intermediate array deleted, in order.
    pub fused: Vec<String>,
}

// @sace-calls fuse_proved_loops
/// Backend hook: [`fuse_proved_loops`] on `mir` when `enabled`, returning `link` re-keyed.
#[must_use]
pub fn fuse_linked(mut link: ProofLink, mir: &mut MirModule, enabled: bool) -> ProofLink {
    if enabled {
        fuse_proved_loops(mir, &mut link);
    }
    link
}

// @sace-calls plan_fusion
// @sace-calls apply_plan
// @sace-calls is_total
/// Fuses every certified producer/consumer loop pair of `mir` (see the module docs), re-keying
/// `link.nodes` onto the rewritten bodies.
pub fn fuse_proved_loops(mir: &mut MirModule, link: &mut ProofLink) -> FuseReport {
    let mut report = FuseReport::default();
    if link.nodes.is_empty() {
        return report;
    }
    for f in &mut mir.functions {
        for _ in 0..MAX_ROUNDS {
            let total = |c: &str| link.is_total(c);
            let Some(plan) = plan_fusion(f, &link.nodes, &total) else { break };
            let arr = plan.arr.clone();
            if !apply_plan(f, &plan, link) {
                break;
            }
            report.fused.push(format!("{}: fused `{arr}`", f.name));
        }
    }
    report
}

// @sace-calls list_at
// @sace-calls rewrite_list
// @sace-calls obligation_site_nodes
/// Rewrites `f` per `plan` and re-keys its certified nodes; `false` (and `f` untouched) when
/// the rewritten body's sites do not line up with the old ones minus `plan.dropped`.
fn apply_plan(f: &mut MirFunction, plan: &FusePlan, link: &mut ProofLink) -> bool {
    let old = obligation_site_nodes(f, &|_| 1);
    let mut body = f.body.clone();
    let mut names = LocalNames::from_fn(f);
    if !list_at(&mut body, &plan.path).is_some_and(|list| rewrite_list(list, plan, &names.fresh("fuse"))) {
        return false;
    }
    std::mem::swap(&mut f.body, &mut body);
    let new = obligation_site_nodes(f, &|_| 1);
    let kept: Vec<_> = old.iter().filter(|(_, n)| !plan.dropped.contains(n)).collect();
    if kept.len() != new.len() || kept.iter().zip(&new).any(|((a, _), (b, _))| a.kind != b.kind) {
        std::mem::swap(&mut f.body, &mut body);
        return false;
    }
    let moved: Vec<_> = kept.iter().zip(&new).filter_map(|((s, o), (_, n))| link.nodes.get(&(*o, s.kind)).map(|t| ((*n, s.kind), *t))).collect();
    for (s, n) in &old {
        link.nodes.remove(&(*n, s.kind));
    }
    link.nodes.extend(moved);
    true
}

/// The statement list `path` leads to from `body`.
fn list_at<'b>(body: &'b mut Vec<MirStmt>, path: &[(usize, usize)]) -> Option<&'b mut Vec<MirStmt>> {
    let Some(((i, b), rest)) = path.split_first() else { return Some(body) };
    let nested = match body.get_mut(*i)? {
        MirStmt::If { then_body, else_body, .. } => [then_body, else_body].into_iter().nth(*b)?,
        MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } if *b == 0 => body,
        MirStmt::Match { arms, .. } => &mut arms.get_mut(*b)?.body,
        _ => return None,
    };
    list_at(nested, rest)
}

// @sace-calls forward_gets
/// Applies `plan` to the (cloned) list: producer `arraySet` -> `let tmp`, consumer gets ->
/// `tmp` with its loop variable renamed to the producer's, hoisted `Let`s above the loop, and
/// the array's `Let` deleted.
fn rewrite_list(list: &mut Vec<MirStmt>, plan: &FusePlan, tmp: &str) -> bool {
    if !(plan.arr_let < plan.first && plan.first < plan.second && plan.second < list.len()) {
        return false;
    }
    let MirStmt::ForRange { body: mut consumer, .. } = list.remove(plan.second) else { return false };
    let hoisted: Vec<MirStmt> = list.drain(plan.first + 1..plan.second).collect();
    let MirStmt::ForRange { body: producer, .. } = &mut list[plan.first] else { return false };
    let Some(slot) = producer.get_mut(plan.set_pos) else { return false };
    let MirStmt::ArraySet { value, .. } = slot else { return false };
    let value = std::mem::replace(value, MirExpr::new(plan.elem.clone(), MirExprKind::Zero));
    *slot = MirStmt::Let { name: tmp.to_owned(), ty: plan.elem.clone(), value };
    let local = |n: &str| MirExpr::new(plan.elem.clone(), MirExprKind::Local(n.to_owned()));
    let got = forward_gets(&mut consumer, plan, &local(tmp));
    producer.append(&mut consumer);
    list.splice(plan.first..plan.first, hoisted);
    list.remove(plan.arr_let);
    got > 0
}

// @sace-calls forward_expr
// @sace-calls stmt_parts_mut
/// In the consumer body: every `arrayGet(arr, v2)` becomes `tmp`, and `v2` becomes `v1`.
/// Returns how many gets were forwarded.
fn forward_gets(body: &mut [MirStmt], plan: &FusePlan, tmp: &MirExpr) -> usize {
    let mut n = 0;
    for s in body {
        let (exprs, bodies) = stmt_parts_mut(s);
        n += exprs.into_iter().map(|e| forward_expr(e, plan, tmp)).sum::<usize>();
        n += bodies.into_iter().map(|b| forward_gets(b, plan, tmp)).sum::<usize>();
    }
    n
}

// @sace-calls expr_children_mut
fn forward_expr(e: &mut MirExpr, plan: &FusePlan, tmp: &MirExpr) -> usize {
    let is = |x: &MirExpr, want: &str| matches!(&x.kind, MirExprKind::Local(n) if n == want);
    match &mut e.kind {
        MirExprKind::ArrayGet { array, index } if is(array, &plan.arr) && is(index, &plan.v2) => {
            *e = tmp.clone();
            return 1;
        }
        MirExprKind::Local(n) if *n == plan.v2 => plan.v1.clone_into(n),
        _ => {}
    }
    expr_children_mut(e).into_iter().map(|c| forward_expr(c, plan, tmp)).sum()
}
