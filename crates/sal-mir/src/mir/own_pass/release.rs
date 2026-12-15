//! Native scope-exit releases (Stress Wave 2C: P1-08, P1-10 .. P1-13).
//!
//! [`insert_scope_releases`] runs on verified `SAL-MIR` in native pipelines only (after the
//! direct-ownership rewrite, never for a source emitter). It gives every compiler-owned
//! `List` / `Map` / `Set` / `Queue` / `Pool` / `Bytes` / `String` handle a release when the scope
//! holding it ends: on fall-through, `break` / `continue` out of it and every `return`
//! (`try` unwinding included). A release is `sal_rt_handle_release(h, keep)`, which drops `h`
//! like its family's `*_drop` but is a silent no-op for null, `keep`, already dropped or stale
//! handles (handles are never reused on a thread). So an explicit `listDrop(xs)` / `defer
//! listDrop(xs)` / `poolDrop(p)` followed by the scope exit never double-frees or traps, while
//! two explicit user drops still trap (P1-27).
//!
//! Which locals are released is decided per function by [`groups`]: locals that may share a
//! handle without a runtime `rc` bump form one alias group, and a group is released only when
//! nothing outlives it (no parameter, returned value, borrowed container read, `Own` box,
//! `Drop` target of an `Own` value or un-retained `String` stored in a container), and all its
//! declared members live in the same block. Values the runtime retains on a container write
//! (child containers, R1) are safe to release after the write. A released `Secret<String>` was
//! marked by its scrub `Drop`, so the runtime zeroes its bytes as it frees them (V2 App 3 P1-B6).
//! [`hoist`] first names unbound fresh values (an unnamed `listNew()` inside a constructor
//! written to a container, P1-11; a nested `stringConcat`) so they are released like locals. A
//! whole-local overwrite of a lone single-handle local releases the old handle right after the
//! new value is stored (unless they are the same).

mod groups;
mod hoist;

use crate::mir::stmt::lowered_ends;
use crate::mir::{MirArm, MirBinding, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType};
use sal_core::builtins::slot_rules::MAX_ALIAS_ELEMS;
use sal_core::builtins::{BuiltinSpec, lookup_builtin_by_rt, types};
use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;

/// The lenient compiler release entry point (`RT_MANIFEST` `Core`): `(handle, keep)`.
pub const RELEASE_SYMBOL: &str = "sal_rt_handle_release";

/// Largest array whose elements are released one by one: the shared slot limit, so every array
/// of handles the checker accepts in a container (or a local) is released, never leaked.
const MAX_RELEASE_ELEMS: usize = MAX_ALIAS_ELEMS;

/// Deepest record / choice / array nesting walked for handle leaves.
const MAX_DEPTH: usize = 16;

const INT64: MirType = MirType::Int(IntWidth::Int64);

/// `true` if runtime `symbol` (or its direct twin) returns a fresh, caller-owned handle: `R1`,
/// clones (`R6`), and `queuePop`, which moves a popped element's child handles out (`R4`).
// @sace-calls lookup_builtin_by_rt
fn allocating(symbol: &str) -> bool {
    lookup_builtin_by_rt(symbol).is_some_and(BuiltinSpec::result_owned)
}

// @sace-calls allocating
// @sace-calls holds_unretained
/// `true` if runtime `symbol`'s result of type `ty` is caller-owned: an allocation, or a popped
/// queue element holding only retained child containers (an un-retained `String` / `Bytes` word
/// stays owned by whoever stored it, so releasing the popped copy could free a live alias).
fn fresh_result(module: &MirModule, symbol: &str, ty: &MirType) -> bool {
    allocating(symbol) && !(symbol.starts_with("sal_rt_queue_pop") && groups::holds_unretained(module, ty, 0))
}

/// A single releasable runtime handle: a typed container (not an `Id`), `String` or `Bytes`.
fn handle_leaf(ty: &MirType) -> bool {
    match ty {
        MirType::Container(family, _) => types::has_flag(family, types::MUTABLE),
        MirType::String | MirType::Bytes => true,
        _ => false,
    }
}

// @sace-calls handle_leaf
/// `true` if a value of `ty` holds a releasable handle reachable through records, choices and
/// small arrays (never through an `Own` box or a view, which own or borrow differently).
fn holds_leaf(module: &MirModule, ty: &MirType, depth: usize) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match ty {
        t if handle_leaf(t) => true,
        MirType::Array(elem, len) => *len <= MAX_RELEASE_ELEMS && holds_leaf(module, elem, depth + 1),
        MirType::Record(n) => module.records.get(n).is_some_and(|r| r.fields.iter().any(|f| holds_leaf(module, &f.ty, depth + 1))),
        MirType::Choice(n) => module.choices.get(n).is_some_and(|c| {
            c.variants.iter().any(|v| v.fields.iter().any(|f| holds_leaf(module, &f.ty, depth + 1)))
        }),
        _ => false,
    }
}

// @sace-calls holds_leaf
/// A local of `ty` may be released: it holds a releasable handle and no `Own` box.
fn releasable_type(module: &MirModule, ty: &MirType) -> bool {
    holds_leaf(module, ty, 0) && !module.needs_drop(ty)
}

// @sace-calls release_function
// @sace-calls has_secret
/// Insert scope-exit releases into every function of `module` (native pipelines only). Returns
/// the number of release calls inserted. Running it twice is not supported (run it once, after
/// [`super::apply_direct_ownership`]). A `$rv` parking a secret result takes the result's
/// qualifiers in `module.scrubs`, so `verify_mir_native` and the backends see secret storage.
pub fn insert_scope_releases(module: &mut MirModule) -> usize {
    let mut functions = std::mem::take(&mut module.functions);
    let mut total = 0;
    for f in &mut functions {
        let (count, parked) = release_function(module, f);
        total += count;
        let qual = module.scrubs.ret_qual(&f.name).clone();
        if qual.has_secret() && !parked.is_empty() {
            let places = &mut module.scrubs.fns.entry(f.name.clone()).or_default().places;
            places.extend(parked.into_iter().map(|rv| (rv, std::iter::once((Vec::new(), qual.clone())).collect())));
        }
    }
    module.functions = functions;
    total
}

// @sace-calls collect
// @sace-calls hoist_block
// @sace-calls plan
// @sace-calls block
fn release_function(module: &MirModule, f: &mut MirFunction) -> (usize, Vec<String>) {
    let mut names = Names::default();
    names.collect(f);
    let mut body = std::mem::take(&mut f.body);
    hoist::hoist_block(module, &mut names, module.scrubs.fns.contains_key(&f.name), &mut body);
    let plan = groups::plan(module, f, &body);
    let mut ins = Inserter { module, plan, names, scopes: Vec::new(), count: 0, parked: Vec::new() };
    ins.block(&mut body, false);
    f.body = body;
    (ins.count, ins.parked)
}

/// Every local name of a function, for fresh compiler names.
#[derive(Default)]
pub(super) struct Names {
    used: BTreeSet<String>,
}

impl Names {
    // @sace-calls collect_stmts
    fn collect(&mut self, f: &MirFunction) {
        self.used.extend(f.params.iter().map(|p| p.name.clone()));
        self.collect_stmts(&f.body);
    }

    fn collect_stmts(&mut self, stmts: &[MirStmt]) {
        for stmt in stmts {
            match stmt {
                MirStmt::Let { name, .. } => {
                    self.used.insert(name.clone());
                }
                MirStmt::If { then_body, else_body, .. } => {
                    self.collect_stmts(then_body);
                    self.collect_stmts(else_body);
                }
                MirStmt::While { body, .. } => self.collect_stmts(body),
                MirStmt::ForRange { var, body, .. } => {
                    self.used.insert(var.clone());
                    self.collect_stmts(body);
                }
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            self.used.extend(bindings.iter().map(|b| b.local.clone()));
                        }
                        self.collect_stmts(&arm.body);
                    }
                }
                _ => {}
            }
        }
    }

    /// A fresh local name `base.N` unused in the function.
    pub(super) fn fresh(&mut self, base: &str) -> String {
        let mut n = self.used.len();
        loop {
            let name = format!("{base}.{n}");
            if self.used.insert(name.clone()) {
                return name;
            }
            n += 1;
        }
    }
}

/// One open block: whether it is a loop body, its released locals declared so far, and the
/// `$sec` copies of released single-handle locals saved right before their `Drop`s.
struct Scope {
    loop_body: bool,
    locals: Vec<(String, MirType)>,
    stash: Vec<(String, String)>,
}

struct Inserter<'m> {
    module: &'m MirModule,
    plan: groups::Plan,
    names: Names,
    scopes: Vec<Scope>,
    count: usize,
    /// `$rv` locals parking a returned value ahead of its releases.
    parked: Vec<String>,
}

impl Inserter<'_> {
    // @sace-calls stmt
    // @sace-calls releases_from
    // @sace-calls lowered_ends
    fn block(&mut self, stmts: &mut Vec<MirStmt>, loop_body: bool) {
        self.scopes.push(Scope { loop_body, locals: Vec::new(), stash: Vec::new() });
        let old = std::mem::take(stmts);
        let mut out = Vec::with_capacity(old.len());
        for stmt in old {
            self.stmt(stmt, &mut out);
        }
        if !lowered_ends(&out) {
            let rel = self.releases_from(self.scopes.len().saturating_sub(1));
            out.extend(rel);
        }
        self.scopes.pop();
        *stmts = out;
    }

    // @sace-calls block
    // @sace-calls releases_from
    // @sace-calls release_value
    // @sace-calls park
    // @sace-calls handle_leaf
    fn stmt(&mut self, stmt: MirStmt, out: &mut Vec<MirStmt>) {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                if self.plan.releasable.contains(&name)
                    && let Some(scope) = self.scopes.last_mut()
                {
                    scope.locals.push((name.clone(), ty.clone()));
                }
                out.push(MirStmt::Let { name, ty, value });
            }
            MirStmt::Assign { place, value } if place.fields.is_empty() && self.plan.reassign.contains(&place.local) => {
                let old = self.names.fresh("$old");
                let read = MirExpr::new(place.ty.clone(), MirExprKind::Local(place.local.clone()));
                out.push(MirStmt::Let { name: old.clone(), ty: place.ty.clone(), value: read.clone() });
                out.push(MirStmt::Assign { place: place.clone(), value });
                out.push(release_call(MirExpr::new(place.ty, MirExprKind::Local(old)), read));
                self.count += 1;
            }
            MirStmt::If { cond, mut then_body, mut else_body } => {
                self.block(&mut then_body, false);
                self.block(&mut else_body, false);
                out.push(MirStmt::If { cond, then_body, else_body });
            }
            MirStmt::While { cond, mut body } => {
                self.block(&mut body, true);
                out.push(MirStmt::While { cond, body });
            }
            MirStmt::ForRange { var, ty, start, end, mut body } => {
                self.block(&mut body, true);
                out.push(MirStmt::ForRange { var, ty, start, end, body });
            }
            MirStmt::Match { scrutinee, mut arms } => {
                for arm in &mut arms {
                    self.block(&mut arm.body, false);
                }
                out.push(MirStmt::Match { scrutinee, arms });
            }
            MirStmt::Return(value) => {
                let rel = self.releases_from(0);
                let value = if rel.is_empty() { value } else { self.park(value, out) };
                out.extend(rel);
                out.push(MirStmt::Return(value));
            }
            exit @ (MirStmt::Break | MirStmt::Continue) => {
                let from = self.scopes.iter().rposition(|s| s.loop_body).unwrap_or(0);
                out.extend(self.releases_from(from));
                out.push(exit);
            }
            // A `Secret` scrub `Drop` marks the buffer, then zeroes the local's handle word: the
            // release that follows it at the exit goes through a copy saved before (P1-B6).
            MirStmt::Drop(place) if place.fields.is_empty() && handle_leaf(&place.ty) && self.plan.releasable.contains(&place.local) => {
                let copy = self.names.fresh("$sec");
                out.push(MirStmt::Let { name: copy.clone(), ty: place.ty.clone(), value: MirExpr::new(place.ty.clone(), MirExprKind::Local(place.local.clone())) });
                if let Some(scope) = self.scopes.last_mut() {
                    scope.stash.push((place.local.clone(), copy));
                }
                out.push(MirStmt::Drop(place));
            }
            other => out.push(other),
        }
    }

    /// Bind a returned value to a fresh local so it is computed before the releases.
    fn park(&mut self, value: Option<MirExpr>, out: &mut Vec<MirStmt>) -> Option<MirExpr> {
        let e = value?;
        if matches!(e.kind, MirExprKind::Local(_) | MirExprKind::Int(_) | MirExprKind::Bool(_) | MirExprKind::Float(_) | MirExprKind::Zero) {
            return Some(e);
        }
        let name = self.names.fresh("$rv");
        self.parked.push(name.clone());
        let ty = e.ty.clone();
        out.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value: e });
        Some(MirExpr::new(ty, MirExprKind::Local(name)))
    }

    // @sace-calls release_value
    /// Releases, innermost first, of every released local of the scopes from index `from` on.
    fn releases_from(&mut self, from: usize) -> Vec<MirStmt> {
        let locals: Vec<(String, MirType)> = self.scopes.iter().skip(from).rev().flat_map(|s| s.locals.iter().rev().cloned()).collect();
        let mut out = Vec::new();
        for (name, ty) in locals {
            // The innermost, latest copy saved before a `Drop` of `name` on this path, if any.
            let saved = self.scopes.iter().rev().find_map(|s| s.stash.iter().rev().find(|(l, _)| *l == name).map(|(_, c)| c.clone()));
            self.release_value(MirExpr::new(ty, MirExprKind::Local(saved.unwrap_or(name))), 0, &mut out);
        }
        out
    }

    // @sace-calls holds_leaf
    // @sace-calls handle_leaf
    // @sace-calls release_call
    // @sace-calls release_choice
    /// Release every handle leaf of side-effect-free place `e`.
    fn release_value(&mut self, e: MirExpr, depth: usize, out: &mut Vec<MirStmt>) {
        let ty = e.ty.clone();
        if depth > MAX_DEPTH || !holds_leaf(self.module, &ty, 0) {
            return;
        }
        match &ty {
            t if handle_leaf(t) => {
                out.push(release_call(e, MirExpr::new(INT64, MirExprKind::Int(0))));
                self.count += 1;
            }
            MirType::Record(name) => {
                let fields = self.module.records.get(name).map(|r| r.fields.clone()).unwrap_or_default();
                for f in fields {
                    let read = MirExpr::new(f.ty.clone(), MirExprKind::Field { base: Box::new(e.clone()), field: f.name.clone() });
                    self.release_value(read, depth + 1, out);
                }
            }
            MirType::Array(elem, len) => {
                for i in 0..*len {
                    let index = MirExpr::new(INT64, MirExprKind::Int(i128::try_from(i).unwrap_or(0)));
                    let read = MirExpr::new((**elem).clone(), MirExprKind::ArrayGet { array: Box::new(e.clone()), index: Box::new(index) });
                    self.release_value(read, depth + 1, out);
                }
            }
            MirType::Choice(name) => self.release_choice(e, name, depth, out),
            _ => {}
        }
    }

    // @sace-calls holds_leaf
    // @sace-calls release_value
    /// `match e { V(fields) => release each handle field, _ => {} }`: only the active variant's
    /// payload is live.
    fn release_choice(&mut self, e: MirExpr, name: &str, depth: usize, out: &mut Vec<MirStmt>) {
        let variants = self.module.choices.get(name).map(|c| c.variants.clone()).unwrap_or_default();
        let mut arms = Vec::with_capacity(variants.len());
        for v in &variants {
            if !v.fields.iter().any(|f| holds_leaf(self.module, &f.ty, 0)) {
                continue;
            }
            let mut bindings = Vec::new();
            let mut body = Vec::new();
            for f in v.fields.iter().filter(|f| holds_leaf(self.module, &f.ty, 0)) {
                let local = self.names.fresh("$rb");
                bindings.push(MirBinding { local: local.clone(), field: f.name.clone(), ty: f.ty.clone() });
                self.release_value(MirExpr::new(f.ty.clone(), MirExprKind::Local(local)), depth + 1, &mut body);
            }
            arms.push(MirArm { pattern: MirPattern::Variant { name: v.name.clone(), tag: v.tag, bindings }, body });
        }
        if arms.is_empty() {
            return;
        }
        if arms.len() < variants.len() {
            arms.push(MirArm { pattern: MirPattern::Wildcard, body: Vec::new() });
        }
        out.push(MirStmt::Match { scrutinee: e, arms });
    }
}

/// `sal_rt_handle_release(handle, keep)` as a statement.
fn release_call(handle: MirExpr, keep: MirExpr) -> MirStmt {
    let kind = MirExprKind::Runtime { symbol: RELEASE_SYMBOL.to_string(), args: vec![handle, keep], check_error: false };
    MirStmt::Expr(MirExpr::new(INT64, kind))
}
