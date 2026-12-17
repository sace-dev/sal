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
//! `Drop` target of an `Own` value or un-retained handle stored in a container), and all its
//! declared members live in the same block. A returned value only skips the scope-exit release:
//! the values its local overwrote are dead and still released. Values the runtime retains on a container write
//! (child containers and `String`s, which it stores as its own copy, R1) are safe to release
//! after the write. A released `Secret<String>` was
//! marked by its scrub `Drop`, so the runtime zeroes its bytes as it frees them (V2 App 3 P1-B6).
//! [`hoist`] first names unbound fresh values (an unnamed `listNew()` inside a constructor
//! written to a container, P1-11; a nested `stringConcat`) so they are released like locals. A
//! whole-local overwrite of a lone single-handle local releases the old handle right after the
//! new value is stored (unless they are the same), then every read-once temporary of its group
//! the statement read (e.g. an `R5` copy passed to a user call). A call of a user function that
//! returns only fresh handles, or a local or parameter-seeded accumulator pinned by one longer-lived
//! plain handle, is released with that handle as `keep` ([`groups`]). A call of a trusted `stdlib.*`
//! `extern function sal_std_*` ([`std_extern_call`]) is treated like an allocating builtin: its
//! handle result (also inside an `Option` / `Result`) is fresh and caller-owned.
//!
//! A `Secret` scrub `Drop` ends the value it scrubs and zeroes its secret handle words, so the
//! value is first copied into a `$sec` local and released through it ([`exits`]): at once for a
//! `lone` local (its overwritten values die there, also in a loop), else at the exits of the
//! local's block (every dead value of an aliased local, not only the last). Each such aggregate
//! copy, and each release `match` payload binding (`$rb.N`) holding a secret, is scrubbed by a
//! `Drop` of its own after the release, so no inline secret outlives the frame (Neon Sign-Off P0-2).

mod exits;
mod groups;
mod hoist;

use crate::mir::container_layout::STR_CLONE_SYMBOL;
use crate::mir::refs::{LocalNames as Names, MatchEnds, block_terminates, expr_children, park_return_local};
use crate::mir::secret_scrub::SecretQual;
use crate::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType, extern_symbol};
use sal_core::builtins::slot_rules::MAX_ALIAS_ELEMS;
use sal_core::builtins::{BuiltinSpec, lookup_builtin_by_rt, types};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// The lenient compiler release entry point (`RT_MANIFEST` `Core`): `(handle, keep)`.
pub const RELEASE_SYMBOL: &str = "sal_rt_handle_release";

/// Name base (`$rb.N`) of the choice payload bindings a release `match` introduces.
const RELEASE_BINDING: &str = "$rb";

/// Recorded qualifiers of a local, by field path (see [`crate::mir::secret_scrub::FnSecrets`]).
type PlaceQuals = BTreeMap<Vec<String>, SecretQual>;

/// Largest array whose elements are released one by one: the shared slot limit, so every array
/// of handles the checker accepts in a container (or a local) is released, never leaked.
const MAX_RELEASE_ELEMS: usize = MAX_ALIAS_ELEMS;

/// Deepest record / choice / array nesting walked for handle leaves.
const MAX_DEPTH: usize = 16;

const INT64: MirType = MirType::Int(IntWidth::Int64);

/// `true` if runtime `symbol` (or its direct twin) returns a fresh, caller-owned handle: `R1`,
/// clones (`R6`, also the `sal_rt_str_clone` copy of a `String` child read), and `queuePop`,
/// which moves a popped element's child handles out (`R4`).
fn allocating(symbol: &str) -> bool {
    symbol == STR_CLONE_SYMBOL || lookup_builtin_by_rt(symbol).is_some_and(BuiltinSpec::result_owned)
}

/// `true` if runtime `symbol`'s result of type `ty` is caller-owned: an allocation, or a popped
/// queue element holding only retained children (child containers and `String` words; an
/// un-retained handle word stays owned by whoever stored it, so releasing the popped copy could
/// free a live alias).
fn fresh_result(module: &MirModule, symbol: &str, ty: &MirType) -> bool {
    allocating(symbol) && !(symbol.starts_with("sal_rt_queue_pop") && groups::holds_unretained(module, ty))
}

/// `true` if `callee` is a trusted `stdlib.*` `extern function sal_std_*` of `module`: like an
/// allocating builtin, every handle it returns is fresh and caller-owned, and it never keeps or
/// returns a handle of its arguments (they are only borrowed for the call), so neither its
/// result nor its arguments join an alias group.
pub(super) fn std_extern_call(module: &MirModule, callee: &str) -> bool {
    extern_symbol(callee).starts_with(sal_core::symbols::STD_EXTERN_PREFIX) && module.externs.iter().any(|e| e.name == callee)
}

/// A single releasable runtime handle: a typed container (not an `Id`), `String` or `Bytes`.
fn handle_leaf(ty: &MirType) -> bool {
    match ty {
        MirType::Container(family, _) => types::has_flag(family, types::MUTABLE),
        MirType::String | MirType::Bytes => true,
        _ => false,
    }
}

/// `true` if a value of `ty` holds a releasable handle reachable through records, choices and
/// small arrays (never through an `Own` box or a view, which own or borrow differently).
// @sace-calls type_any
fn holds_leaf(module: &MirModule, ty: &MirType) -> bool {
    module.type_any(ty, MAX_DEPTH, false, &|t| match t {
        t if handle_leaf(t) => Some(true),
        MirType::Array(_, len) if *len > MAX_RELEASE_ELEMS => Some(false),
        _ => None,
    })
}

/// A local of `ty` may be released: it holds a releasable handle and no `Own` box.
fn releasable_type(module: &MirModule, ty: &MirType) -> bool {
    holds_leaf(module, ty) && !module.needs_drop(ty)
}

/// Insert scope-exit releases into every function of `module` (native pipelines only). Returns
/// the number of release calls inserted. Running it twice is not supported (run it once, after
/// [`super::apply_direct_ownership`]). A `$rv` parking a secret result takes the result's
/// qualifiers in `module.scrubs`, so `verify_mir_native` and the backends see secret storage;
/// so do a `$sec` copy of a scrubbed aggregate and a secret `$rb.N` payload binding (each is
/// scrubbed itself after its release).
// @sace-calls register_ret_temps
// @sace-calls fresh_returning
pub fn insert_scope_releases(module: &mut MirModule) -> usize {
    let fresh = groups::fresh_returning(module);
    let mut functions = std::mem::take(&mut module.functions);
    let outputs = sal_core::parallel::par_map_mut(&mut functions, 32, |f| release_function(module, &fresh, f));
    let mut total = 0;
    for (f, (count, parked, quals)) in functions.iter().zip(outputs) {
        total += count;
        module.scrubs.register_ret_temps(&f.name, parked);
        if !quals.is_empty() {
            module.scrubs.fns.entry(f.name.clone()).or_default().places.extend(quals);
        }
    }
    module.functions = functions;
    total
}

// @sace-calls from_fn
fn release_function(module: &MirModule, fresh: &BTreeSet<String>, f: &mut MirFunction) -> (usize, Vec<String>, Vec<(String, PlaceQuals)>) {
    let mut names = Names::from_fn(f);
    let mut body = std::mem::take(&mut f.body);
    hoist::hoist_block(module, &mut names, module.scrubs.fns.contains_key(&f.name), &mut body);
    let plan = groups::plan(module, fresh, f, &body);
    if plan.releasable.is_empty() && plan.reassign.is_empty() && plan.guarded.is_empty() {
        f.body = body;
        return (0, Vec::new(), Vec::new());
    }
    let mut ins = Inserter { module, fresh, func: f.name.clone(), plan, names, scopes: Vec::new(), count: 0, parked: Vec::new(), quals: Vec::new() };
    ins.block(&mut body, false);
    f.body = body;
    (ins.count, ins.parked, ins.quals)
}

struct Scope {
    loop_body: bool,
    /// Released locals of the block and the `keep` of their releases.
    locals: Vec<(String, MirType, MirExpr)>,
    /// `(original, copy, type)` of every dead value saved before a scrub `Drop` in this block.
    stash: Vec<(String, String, MirType)>,
    /// Locals whose current value was ended by a `Drop` in this block (cleared on reassignment).
    dropped: Vec<String>,
}

struct Inserter<'m> {
    module: &'m MirModule,
    /// User functions returning only fresh handles.
    fresh: &'m BTreeSet<String>,
    /// Name of the function being rewritten (its `module.scrubs` entry).
    func: String,
    plan: groups::Plan,
    names: Names,
    scopes: Vec<Scope>,
    count: usize,
    /// `$rv` locals parking a returned value ahead of its releases.
    parked: Vec<String>,
    /// Qualifiers of the secret locals this pass introduces (aggregate `$sec` copies, `$rb.N`).
    quals: Vec<(String, PlaceQuals)>,
}

impl Inserter<'_> {
    // @sace-calls block_terminates
    fn block(&mut self, stmts: &mut Vec<MirStmt>, loop_body: bool) {
        self.scopes.push(Scope { loop_body, locals: Vec::new(), stash: Vec::new(), dropped: Vec::new() });
        let old = std::mem::take(stmts);
        let mut out = Vec::with_capacity(old.len());
        for stmt in old {
            self.stmt(stmt, &mut out);
        }
        if !block_terminates(MatchEnds::Verified(self.module), &out) {
            let rel = self.exit_releases(self.scopes.len().saturating_sub(1));
            out.extend(rel);
        }
        self.scopes.pop();
        *stmts = out;
    }

    // @sace-calls overwrite
    fn stmt(&mut self, stmt: MirStmt, out: &mut Vec<MirStmt>) {
        if let MirStmt::Assign { place, .. } = &stmt
            && place.fields.is_empty()
        {
            // A new value: no `Drop` has ended it yet.
            self.scopes.iter_mut().for_each(|s| s.dropped.retain(|l| *l != place.local));
        }
        match stmt {
            MirStmt::Let { name, ty, value } => {
                let keep = if self.plan.releasable.contains(&name) {
                    Some(MirExpr::new(INT64, MirExprKind::Int(0)))
                } else {
                    self.plan.guarded.get(&name).map(|(g, gty)| MirExpr::new(gty.clone(), MirExprKind::Local(g.clone())))
                };
                if let Some(keep) = keep
                    && let Some(scope) = self.scopes.last_mut()
                {
                    scope.locals.push((name.clone(), ty.clone(), keep));
                }
                out.push(MirStmt::Let { name, ty, value });
            }
            MirStmt::Assign { place, value } if place.fields.is_empty() && self.plan.reassign.contains_key(&place.local) => {
                self.overwrite(place, value, out);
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
                let rel = self.exit_releases(0);
                let value = if rel.is_empty() { value } else { self.park(value, out) };
                out.extend(rel);
                out.push(MirStmt::Return(value));
            }
            exit @ (MirStmt::Break | MirStmt::Continue) => {
                let from = self.scopes.iter().rposition(|s| s.loop_body).unwrap_or(0);
                out.extend(self.exit_releases(from));
                out.push(exit);
            }
            // A `Secret` scrub `Drop` ends the local's value, then zeroes its secret handle words:
            // the value is released through a copy saved before (P1-B6), for a single handle or a
            // record / choice / array holding one (SAL 1.1.5 W4A).
            MirStmt::Drop(place)
                if place.fields.is_empty() && (handle_leaf(&place.ty) || place.ty.is_aggregate()) && self.plan.releasable.contains(&place.local) =>
            {
                self.scrubbed_drop(place, out);
            }
            other => out.push(other),
        }
    }

    // @sace-calls fresh
    // @sace-calls reads_local
    // @sace-calls release_call
    // @sace-calls fresh_value
    /// Whole-local overwrite of a `reassign` local: release the old handle once the new value is
    /// stored, then each read-once temporary of its group that `value` reads (read only here, so
    /// dead now; Audit 2/2 M1: an `R5` copy handed to a user call in a loop leaked per iteration).
    /// `keep` is the new value, so a temporary the call handed back (`longer(b, $al)`) survives,
    /// and a temporary holding the old handle (a `$t` spill of it) is a no-op second release.
    /// With a parameter guard, only a fresh `value` releases, with `keep` = the parameter: the
    /// old value may be the caller's handle, but no handle equals the fresh one.
    fn overwrite(&mut self, place: MirPlace, value: MirExpr, out: &mut Vec<MirStmt>) {
        let Some(entry) = self.plan.reassign.get(&place.local) else { return out.push(MirStmt::Assign { place, value }) };
        let read = MirExpr::new(place.ty.clone(), MirExprKind::Local(place.local.clone()));
        let keep = match &entry.guard {
            None => read.clone(),
            Some((g, gty)) if groups::fresh_value(self.module, self.fresh, &value) => MirExpr::new(gty.clone(), MirExprKind::Local(g.clone())),
            Some(_) => return out.push(MirStmt::Assign { place, value }),
        };
        let temps: Vec<(String, MirType)> = entry.temps.iter().filter(|(t, _)| reads_local(&value, t)).cloned().collect();
        let old = self.names.fresh("$old");
        out.push(MirStmt::Let { name: old.clone(), ty: place.ty.clone(), value: read });
        out.push(MirStmt::Assign { place: place.clone(), value });
        out.push(release_call(MirExpr::new(place.ty, MirExprKind::Local(old)), keep.clone()));
        for (name, ty) in temps {
            out.push(release_call(MirExpr::new(ty, MirExprKind::Local(name)), keep.clone()));
            self.count += 1;
        }
        self.count += 1;
    }

    /// Bind a returned value to a fresh local so it is computed before the releases.
    // @sace-calls park_return_local
    fn park(&mut self, value: Option<MirExpr>, out: &mut Vec<MirStmt>) -> Option<MirExpr> {
        let e = value?;
        if matches!(e.kind, MirExprKind::Local(_) | MirExprKind::Int(_) | MirExprKind::Bool(_) | MirExprKind::Float(_) | MirExprKind::Zero) {
            return Some(e);
        }
        let (name, expr) = park_return_local(&mut self.names, "$rv", e, out);
        self.parked.push(name);
        Some(expr)
    }
}

/// `true` if `e` reads local `name` as a value (anywhere inside it).
// @sace-calls expr_children
fn reads_local(e: &MirExpr, name: &str) -> bool {
    matches!(&e.kind, MirExprKind::Local(n) if n == name) || expr_children(e).into_iter().any(|c| reads_local(c, name))
}

/// `sal_rt_handle_release(handle, keep)` as a statement.
fn release_call(handle: MirExpr, keep: MirExpr) -> MirStmt {
    let kind = MirExprKind::Runtime { symbol: RELEASE_SYMBOL.to_string(), args: vec![handle, keep], check_error: false };
    MirStmt::Expr(MirExpr::new(INT64, kind))
}
