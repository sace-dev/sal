//! Field-path MVS aliasing between the arguments of one call.
//!
//! Each argument accesses a place path (`bank`, `bank.low`, ...). Two accesses
//! conflict iff one path is a segment-prefix of (or equal to) the other and at
//! least one of them is `edit` or `take`. `take` only moves whole variables, so
//! `edit bank.low, edit bank.high` is allowed while `edit bank.low, read bank`
//! and `take bank, read bank.high` are rejected.

use super::FnChecker;
use super::branch_expr::walk_branch_expr;
use super::calls::CallAliasTracker;
use super::closure_rules::{branch_tails, merge_borrow};
use super::closures::syntactic_captures;
use crate::ast::{CallArg, Expr, ParamMode, Span, Stmt, TypeExpr};

/// One argument's access to a variable or dotted field path.
#[derive(Debug, Clone)]
pub(crate) struct PlaceAccess {
    path: Vec<String>,
    mode: ParamMode,
}

impl PlaceAccess {
    fn overlaps(&self, other: &Self) -> bool {
        self.path.iter().zip(&other.path).all(|(a, b)| a == b)
    }

    // @sace-calls overlaps
    fn conflicts_with(&self, other: &Self) -> bool {
        self.overlaps(other) && (self.mode != ParamMode::Read || other.mode != ParamMode::Read)
    }
}

fn place_of(expr: &Expr) -> Option<Vec<String>> {
    expr.place_path().map(|path| path.into_iter().map(str::to_string).collect())
}

/// Place paths an expression reads and writes. Reads are the maximal place
/// sub-expressions (`s.a` in `f(s.a)`); writes are nested `edit` arguments of calls and
/// assignment targets inside `if` / `match` branch expressions.
#[derive(Default)]
struct PlaceUses {
    reads: Vec<Vec<String>>,
    writes: Vec<Vec<String>>,
}

impl PlaceUses {
    // @sace-calls walk_branch_expr, place_of, collect_arg
    fn collect(&mut self, expr: &Expr) {
        if let Some(path) = place_of(expr) {
            self.reads.push(path);
            return;
        }
        match expr {
            // @sace-calls collect_arg
            Expr::Call { args, .. } => {
                for arg in args {
                    self.collect_arg(arg);
                }
            }
            Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
                self.collect(receiver);
                for arg in args {
                    self.collect_arg(arg);
                }
            }
            Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } | Expr::ArrayLit { .. } | Expr::Unsafe { .. } => {
                let mut targets = Vec::new();
                let mut nested = Self::default();
                walk_branch_expr(
                    expr,
                    &mut |stmt| {
                        if let Stmt::Assign { target, .. } = stmt
                            && let Some(path) = place_of(target)
                        {
                            targets.push(path);
                        }
                    },
                    &mut |sub| nested.collect(sub),
                );
                self.writes.extend(targets);
                self.reads.extend(nested.reads);
                self.writes.extend(nested.writes);
            }
            Expr::FieldAccess { base: inner, .. }
            | Expr::UnitWrap { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Unary { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Try { expr: inner, .. } => self.collect(inner),
            Expr::Binary { lhs, rhs, .. } => {
                self.collect(lhs);
                self.collect(rhs);
            }
            Expr::ChainedCmp { operands, .. } => {
                for operand in operands {
                    self.collect(operand);
                }
            }
            Expr::IntLit(..)
            | Expr::FloatLit(..)
            | Expr::BoolLit(..)
            | Expr::StrLit(..)
            | Expr::Var(..)
            | Expr::GenericValue { .. } => {}
            // A closure accesses what it captures: `read` captures read, `edit` and `take`
            // captures need the place exclusively (`ClosuresModel.lean::canCapture`).
            // @sace-calls syntactic_captures
            Expr::Closure { params, body, .. } => {
                for (name, mode) in syntactic_captures(params, body) {
                    let uses = if mode == ParamMode::Read { &mut self.reads } else { &mut self.writes };
                    uses.push(vec![name]);
                }
            }
        }
    }

    fn collect_arg(&mut self, arg: &CallArg) {
        match place_of(&arg.expr) {
            Some(path) if arg.mode == ParamMode::Edit => self.writes.push(path),
            None if arg.mode == ParamMode::Edit => {
                if let Some(path) = place_of(arg.expr.array_place().0) {
                    self.writes.push(path);
                }
                self.collect(&arg.expr);
            }
            _ => self.collect(&arg.expr),
        }
    }
}

/// Exclusive accesses to `names`: what a call through a closure does to its `edit` captures.
pub(super) fn edit_accesses(names: Vec<String>) -> Vec<PlaceAccess> {
    names.into_iter().map(|name| PlaceAccess { path: vec![name], mode: ParamMode::Edit }).collect()
}

/// The accesses one argument makes, plus the exclusive accesses of every closure local it
/// passes along (`ho(f, x)` and `two(f, f)` alias `f`'s `edit` captures).
// @sace-calls direct_accesses
// @sace-calls live_closure_edits
// @sace-calls check_edits_unborrowed
fn arg_accesses(checker: &mut FnChecker<'_>, arg: &CallArg, mode: ParamMode) -> Vec<PlaceAccess> {
    let mut accesses = direct_accesses(checker, arg, mode);
    let edits: Vec<String> = accesses
        .iter()
        .filter_map(|a| a.path.first().and_then(|root| checker.locals.get(root)))
        .flat_map(|b| checker.live_closure_edits(b.id))
        .collect();
    // The callee may run the closure, mutating its `edit` captures under a live slice.
    checker.check_edits_unborrowed(&edits, arg.span, "pass a closure that edits");
    accesses.extend(edit_accesses(edits));
    accesses
}

/// The accesses one argument makes. Non-place expressions read every place they mention
/// and `edit` every place they write (nested `edit` arguments, branch assignments).
// @sace-calls collect
fn direct_accesses(
    checker: &mut FnChecker<'_>,
    arg: &CallArg,
    mode: ParamMode,
) -> Vec<PlaceAccess> {
    match place_of(&arg.expr) {
        Some(mut path) if mode == ParamMode::Take && path.len() > 1 => {
            let dotted = path.join(".");
            path.truncate(1);
            checker.push(
                arg.span,
                format!("cannot `take` field path `{dotted}`: `take` moves a whole variable"),
                Some(format!("pass `take {}` or copy the field with `read`", path.join("."))),
            );
            vec![PlaceAccess { path, mode }]
        }
        Some(path) => vec![PlaceAccess { path, mode }],
        None => {
            let mut uses = PlaceUses::default();
            uses.collect(&arg.expr);
            let writes = uses.writes.into_iter().map(|path| (path, ParamMode::Edit));
            let reads = uses.reads.into_iter().map(|path| (path, ParamMode::Read));
            writes
                .chain(reads)
                .filter(|(path, _)| path.first().is_some_and(|root| checker.locals.contains_key(root)))
                .map(|(path, mode)| PlaceAccess { path, mode })
                .collect()
        }
    }
}

fn conflict_message(next: &PlaceAccess, prev: &PlaceAccess, sig_name: &str) -> String {
    let name = next.path.join(".");
    let prefix = "MVS aliasing violation";
    match (next.mode, prev.mode) {
        (ParamMode::Edit, _) => format!(
            "{prefix}: `{name}` cannot be passed as `edit` while also accessed in the same call to `{sig_name}`"
        ),
        (ParamMode::Take, _) => format!(
            "{prefix}: `{name}` cannot be moved via `take` while also accessed in the same call"
        ),
        (ParamMode::Read, ParamMode::Take) => format!(
            "{prefix}: `{name}` cannot be passed as `read` while moved via `take` in the same call"
        ),
        (ParamMode::Read, _) => format!(
            "{prefix}: `{name}` cannot be passed as `read` while exclusively borrowed via `edit` in the same call"
        ),
    }
}

/// Records `arg`'s accesses and reports overlaps with earlier arguments of the same call.
// @sace-calls record_access_exempt
pub(super) fn record_arg_access(
    checker: &mut FnChecker<'_>,
    sig_name: &str,
    arg: &CallArg,
    mode: ParamMode,
    tracker: &mut CallAliasTracker,
) {
    let exempt = usize::from(matches!(sig_name, "sliceSet" | "subSliceEdit") && mode == ParamMode::Read
        && !checker.table.functions.contains_key(sig_name));
    record_access_exempt(checker, sig_name, arg, mode, exempt, tracker);
}

/// Aliasing for a call that edits `target` after copying its `read` `operands` out
/// (`arraySet`). With `copy_out`, plain reads in the operands may overlap the edited place
/// itself; nested writes, closure `edit` captures and operand-vs-operand overlaps are still
/// reported.
// @sace-calls direct_accesses
// @sace-calls record_access_exempt
pub(super) fn record_copy_out_call<'a>(
    checker: &mut FnChecker<'_>,
    sig_name: &str,
    target: &CallArg,
    operands: impl IntoIterator<Item = &'a CallArg>,
    copy_out: bool,
) {
    // `arg_accesses` lists the direct accesses first, then the closure captures they carry.
    let exempt = if copy_out { direct_accesses(checker, target, ParamMode::Edit).len() } else { 0 };
    let mut tracker = CallAliasTracker::default();
    record_access_exempt(checker, sig_name, target, ParamMode::Edit, 0, &mut tracker);
    for arg in operands {
        record_access_exempt(checker, sig_name, arg, ParamMode::Read, exempt, &mut tracker);
    }
}

// @sace-calls arg_accesses
// @sace-calls conflict_message
// @sace-calls conflicts_with
fn record_access_exempt(
    checker: &mut FnChecker<'_>,
    sig_name: &str,
    arg: &CallArg,
    mode: ParamMode,
    exempt: usize,
    tracker: &mut CallAliasTracker,
) {
    let accesses = arg_accesses(checker, arg, mode);
    for next in &accesses {
        let skip = if next.mode == ParamMode::Read { exempt } else { 0 };
        if let Some(prev) = tracker.accesses.iter().skip(skip).find(|prev| prev.conflicts_with(next)) {
            let message = conflict_message(next, prev, sig_name);
            checker.push(arg.span, message, None);
        }
    }
    for access in &accesses {
        if let Some(root) = access.path.first() {
            tracker.all_roots.insert(root.clone());
            if access.mode == ParamMode::Take {
                tracker.taken_roots.insert(root.clone());
            }
        }
    }
    tracker.accesses.extend(accesses);
}

impl FnChecker<'_> {
    /// Outer bindings a closure-valued expression holds `edit` captures of: a closure literal,
    /// a local bound to one, a branch value, a call that may hand one back (`id(f)`), or a
    /// field (`b.val`) or `try` payload of one of those.
    // @sace-calls captures_of
    // @sace-calls branch_tails
    // @sace-calls call_result_type
    // @sace-calls may_hold_fn
    pub(super) fn closure_edit_origins(&self, expr: &Expr) -> Vec<(String, u64)> {
        match expr {
            // A captured closure's own `edit` captures travel with the literal: `g` calling `f`
            // edits whatever `f` edit-captures, so `apply(big, g)` aliases like `apply(big, f)`.
            Expr::Closure { params, body, .. } => self
                .captures_of(params, body)
                .into_iter()
                .filter_map(|(name, mode)| self.locals.get(&name).map(|b| (name, mode, b.id)))
                .flat_map(|(name, mode, id)| {
                    let own = (mode == ParamMode::Edit).then_some((name, id));
                    let nested = self.closure_edits.get(&id).map(|e| e.origins.clone()).unwrap_or_default();
                    own.into_iter().chain(nested)
                })
                .collect(),
            Expr::Var(name, _) => {
                let edits = self.locals.get(name).and_then(|b| self.closure_edits.get(&b.id));
                edits.map(|e| e.origins.clone()).unwrap_or_default()
            }
            Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } => {
                branch_tails(expr).into_iter().flat_map(|t| self.closure_edit_origins(t)).collect()
            }
            Expr::Call { args, .. } | Expr::CallExpr { args, .. } | Expr::MethodCall { args, .. } => {
                let ret = self.call_result_type(expr);
                if ret.is_some_and(|r| r.has_type_param() || self.table.holds_fn(&r)) {
                    args.iter().flat_map(|a| self.closure_edit_origins(&a.expr)).collect()
                } else {
                    Vec::new()
                }
            }
            Expr::FieldAccess { base, .. } if self.may_hold_fn(expr) => self.closure_edit_origins(base),
            Expr::Try { expr: inner, .. } => self.closure_edit_origins(inner),
            _ => Vec::new(),
        }
    }

    /// Records the `edit` captures the function-holding local `name` may hold after
    /// `name = value`, on top of those it may still hold from an earlier binding.
    // @sace-calls closure_edit_origins
    // @sace-calls holds_fn
    // @sace-calls merge_borrow
    pub(super) fn note_closure_edits(&mut self, name: &str, value: &Expr) {
        let Some(id) = self.locals.get(name).filter(|b| self.table.holds_fn(&b.ty)).map(|b| b.id) else {
            return;
        };
        let origins = self.closure_edit_origins(value);
        if !origins.is_empty() {
            merge_borrow(&mut self.closure_edits, id, name, origins);
        }
    }

    /// Declared type of a local, field path, `try` payload or call result (`h`, `b.val`,
    /// `try mk()`, `wrap(f)`), as far as it is known without checking `expr` again.
    // @sace-calls record_instance
    // @sace-calls call_result_type
    pub(super) fn value_type(&self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::Var(name, _) => self.locals.get(name).map(|b| b.ty.clone()),
            Expr::FieldAccess { base, field, .. } => {
                let (_, fields) = self.table.record_instance(&self.value_type(base)?)?;
                fields.into_iter().find(|f| f.name == *field).map(|f| f.ty)
            }
            Expr::Try { expr: inner, .. } => match self.value_type(inner)? {
                TypeExpr::Generic { name, args } if name == "Option" || name == "Result" => args.into_iter().next(),
                _ => None,
            },
            Expr::Call { .. } | Expr::CallExpr { .. } | Expr::MethodCall { .. } => self.call_result_type(expr),
            _ => None,
        }
    }

    /// `expr` may hold a function: its type is unknown, opaque (`a`) or holds one.
    // @sace-calls value_type
    // @sace-calls holds_fn
    pub(super) fn may_hold_fn(&self, expr: &Expr) -> bool {
        self.value_type(expr).is_none_or(|ty| ty.has_type_param() || self.table.holds_fn(&ty))
    }

    /// Pattern bindings (ids from `first`) of a `match` on a closure-holding scrutinee hold
    /// whatever it borrows or edit-captures (`case Some(g)` of a borrowing `o`).
    // @sace-calls closure_borrows
    // @sace-calls closure_edit_origins
    // @sace-calls holds_fn
    // @sace-calls merge_borrow
    pub(super) fn note_pattern_closures(&mut self, first: u64, scrutinee: &Expr) {
        let borrows = self.closure_borrows(scrutinee).map(|(_, origins)| origins);
        let edits = self.closure_edit_origins(scrutinee);
        if borrows.is_none() && edits.is_empty() {
            return;
        }
        let table = self.table;
        let bound: Vec<(String, u64)> = self
            .locals
            .iter()
            .filter(|(_, b)| b.id >= first && table.holds_fn(&b.ty))
            .map(|(name, b)| (name.clone(), b.id))
            .collect();
        for (name, id) in bound {
            if let Some(origins) = &borrows {
                merge_borrow(&mut self.slice_borrows, id, &name, origins.clone());
            }
            if !edits.is_empty() {
                merge_borrow(&mut self.closure_edits, id, &name, edits.clone());
            }
        }
    }

    /// A call through a closure mutates its live `edit` captures `names` before its arguments
    /// are read: they seed the call's aliasing, and no live slice may borrow them.
    // @sace-calls check_edits_unborrowed
    // @sace-calls edit_accesses
    pub(super) fn seed_closure_call(&mut self, names: Vec<String>, span: Span) {
        self.check_edits_unborrowed(&names, span, "call a closure that edits");
        self.call_seed = edit_accesses(names);
    }

    /// Names of the still-bound storage the closure local `binding_id` edit-captures (storage
    /// outside a closure body's own scope stays bound for the whole body).
    pub(super) fn live_closure_edits(&self, binding_id: u64) -> Vec<String> {
        let Some(edits) = self.closure_edits.get(&binding_id) else { return Vec::new() };
        let live = |(name, id): &&(String, u64)| self.locals.get(name).is_none_or(|b| b.id == *id);
        edits.origins.iter().filter(live).map(|(name, _)| name.clone()).collect()
    }

    /// The live closure local holding an `edit` capture of binding `name` (id `id`), if any.
    pub(super) fn edit_capture_holder(&self, name: &str, id: u64) -> Option<String> {
        self.closure_edits.iter().find_map(|(closure_id, edits)| {
            let live = self.locals.get(&edits.name).is_some_and(|b| b.id == *closure_id);
            (live && edits.origins.iter().any(|(n, oid)| n == name && *oid == id)).then(|| edits.name.clone())
        })
    }
}
