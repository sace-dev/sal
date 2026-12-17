//! `SAL-MIR` traversal helpers: direct child expressions / bodies of every node, pre-order
//! statement walks, block-termination queries, per-function fresh local naming, return-value
//! parking, the reachable call and aggregate-type collector used by `--entry` tree-shaking,
//! `Decimal` use scans, and call redirection by node identity.

use super::{MirArg, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirPattern, MirStmt, MirType, ViewOp, mir_match_exhaustive};
use std::collections::{BTreeMap, BTreeSet};

/// Mutable [`stmt_parts`].
pub(crate) fn stmt_parts_mut(stmt: &mut MirStmt) -> (Vec<&mut MirExpr>, Vec<&mut Vec<MirStmt>>) {
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
        MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body, else_body]),
        MirStmt::While { cond, body } => (vec![cond], vec![body]),
        MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body]),
        MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
        MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter_mut().map(|a| &mut a.body).collect()),
        MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
    }
}

/// Renames the callee of every call expression in `body` whose node address (as
/// [`super::obligation_site_nodes`] anchors it on this very body) is a key of `to`. Renaming
/// moves no node, so other address-keyed facts about `body` stay valid. Returns the count.
pub fn redirect_calls(body: &mut [MirStmt], to: &BTreeMap<usize, String>) -> usize {
    let mut n = 0;
    for stmt in body {
        let (exprs, bodies) = stmt_parts_mut(stmt);
        n += exprs.into_iter().map(|e| redirect_expr(e, to)).sum::<usize>();
        n += bodies.into_iter().map(|b| redirect_calls(b, to)).sum::<usize>();
    }
    n
}

fn redirect_expr(e: &mut MirExpr, to: &BTreeMap<usize, String>) -> usize {
    let addr = std::ptr::from_ref::<MirExpr>(e).addr();
    let mut n = 0;
    if let (Some(name), MirExprKind::Call { callee, .. }) = (to.get(&addr), &mut e.kind) {
        callee.clone_from(name);
        n += 1;
    }
    n + expr_children_mut(e).into_iter().map(|c| redirect_expr(c, to)).sum::<usize>()
}

/// Direct sub-expressions of `e` in evaluation order (call `edit` places are not expressions).
pub(crate) fn expr_children(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Field { base: inner, .. }
        | MirExprKind::Unary { operand: inner, .. }
        | MirExprKind::Cast(inner)
        | MirExprKind::BitCount(_, inner)
        | MirExprKind::OwnNew(inner)
        | MirExprKind::DeepClone(inner)
        | MirExprKind::Unbox { boxed: inner, .. } => vec![inner],
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![a, b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| match a {
            MirArg::Value(v) => Some(v),
            MirArg::Place(_) => None,
        }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
            args.iter().collect()
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => Vec::new(),
    }
}

/// Mutable [`expr_children`].
pub(crate) fn expr_children_mut(e: &mut MirExpr) -> Vec<&mut MirExpr> {
    match &mut e.kind {
        MirExprKind::Field { base: inner, .. }
        | MirExprKind::Unary { operand: inner, .. }
        | MirExprKind::Cast(inner)
        | MirExprKind::BitCount(_, inner)
        | MirExprKind::OwnNew(inner)
        | MirExprKind::DeepClone(inner)
        | MirExprKind::Unbox { boxed: inner, .. } => vec![inner],
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![a, b],
        MirExprKind::Call { args, .. } => args.iter_mut().filter_map(|a| match a {
            MirArg::Value(v) => Some(v),
            MirArg::Place(_) => None,
        }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
            args.iter_mut().collect()
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter_mut().map(|(_, v)| v).collect(),
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => Vec::new(),
    }
}

/// Expressions owned directly by `stmt` and its nested statement bodies.
pub(crate) fn stmt_parts(stmt: &MirStmt) -> (Vec<&MirExpr>, Vec<&[MirStmt]>) {
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
        MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body, else_body]),
        MirStmt::While { cond, body } => (vec![cond], vec![body]),
        MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body]),
        MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
        MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
        MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
    }
}

/// Visit every statement of `body` in source pre-order (a statement, then its nested bodies
/// left to right).
pub(crate) fn for_each_stmt<'a>(body: &'a [MirStmt], visit: &mut impl FnMut(&'a MirStmt)) {
    for stmt in body {
        visit(stmt);
        for nested in stmt_parts(stmt).1 {
            for_each_stmt(nested, visit);
        }
    }
}

/// How [`block_terminates`] checks `Match` exhaustiveness and unconditional traps.
#[derive(Clone, Copy)]
pub(crate) enum MatchEnds<'m> {
    /// Only matches with a wildcard arm (no module context, e.g. `fold_constants`).
    Wildcard,
    /// Freshly lowered checked source: every non-empty `Match` is exhaustive.
    Checked,
    /// Module-verified exhaustiveness via [`mir_match_exhaustive`], plus unconditional `TrapIf`.
    Verified(&'m MirModule),
}

/// `true` if `stmt` unconditionally leaves the current block (never falls through).
fn stmt_terminates(mode: MatchEnds<'_>, stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => true,
        MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Bool(true), .. }, .. } => matches!(mode, MatchEnds::Verified(_)),
        MirStmt::If { then_body, else_body, .. } => block_terminates(mode, then_body) && block_terminates(mode, else_body),
        MirStmt::Match { scrutinee, arms } => {
            let exhaustive = match mode {
                MatchEnds::Wildcard => arms.iter().any(|a| a.pattern == MirPattern::Wildcard),
                MatchEnds::Checked => !arms.is_empty(),
                MatchEnds::Verified(m) => mir_match_exhaustive(m, &scrutinee.ty, arms),
            };
            exhaustive && arms.iter().all(|a| block_terminates(mode, &a.body))
        }
        _ => false,
    }
}

/// `true` if control never falls off the end of `stmts`.
pub(crate) fn block_terminates(mode: MatchEnds<'_>, stmts: &[MirStmt]) -> bool {
    stmts.last().is_some_and(|s| stmt_terminates(mode, s))
}

/// Per-function local name table for generating fresh non-colliding temporaries.
#[derive(Default)]
pub(crate) struct LocalNames {
    used: BTreeSet<String>,
}

impl LocalNames {
    /// Collect every parameter, `let`, `for` variable and `match` payload binding of `f`.
    pub(crate) fn from_fn(f: &MirFunction) -> Self {
        let mut names = Self::default();
        names.used.extend(f.params.iter().map(|p| p.name.clone()));
        for_each_stmt(&f.body, &mut |stmt| match stmt {
            MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => {
                names.used.insert(name.clone());
            }
            MirStmt::Match { arms, .. } => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        names.used.extend(bindings.iter().map(|b| b.local.clone()));
                    }
                }
            }
            _ => {}
        });
        names
    }

    /// A fresh local name `base.N` unused in the function.
    pub(crate) fn fresh(&mut self, base: &str) -> String {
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

/// Bind `value` to a fresh `prefix.N` local emitted into `out`, returning `(name, Local(name))`.
// @sace-calls fresh
pub(crate) fn park_return_local(names: &mut LocalNames, prefix: &str, value: MirExpr, out: &mut Vec<MirStmt>) -> (String, MirExpr) {
    let name = names.fresh(prefix);
    let ty = value.ty.clone();
    out.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value });
    (name.clone(), MirExpr::new(ty, MirExprKind::Local(name)))
}

/// Calls and aggregate types referenced by reachable `SAL-MIR` code.
#[derive(Debug, Default)]
pub(super) struct TypeRefs {
    pub calls: BTreeSet<String>,
    types: BTreeSet<String>,
}

/// Every record / choice named anywhere inside `ty`, including the type arguments of
/// containers (`Queue<Order>`, `Map<K, Own<R>>`, ...), so tree-shaking keeps them.
fn aggregate_names<'t>(ty: &'t MirType, out: &mut Vec<&'t str>) {
    match ty {
        MirType::Record(n) | MirType::Choice(n) => out.push(n),
        MirType::Array(elem, _) | MirType::Own(elem) | MirType::Slice(elem) => aggregate_names(elem, out),
        MirType::Container(_, args) => {
            for arg in args {
                aggregate_names(arg, out);
            }
        }
        _ => {}
    }
}

impl TypeRefs {
    fn ty(&mut self, ty: &MirType) {
        let mut names = Vec::new();
        aggregate_names(ty, &mut names);
        self.types.extend(names.into_iter().map(str::to_string));
    }

    pub fn visit_function(&mut self, f: &MirFunction) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
        self.stmts(&f.body);
    }

    pub fn visit_extern(&mut self, f: &MirExtern) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
    }

    fn stmts(&mut self, stmts: &[MirStmt]) {
        for stmt in stmts {
            match stmt {
                MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. } => self.ty(ty),
                MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => self.ty(&place.ty),
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            bindings.iter().for_each(|b| self.ty(&b.ty));
                        }
                    }
                }
                _ => {}
            }
            let (exprs, bodies) = stmt_parts(stmt);
            exprs.into_iter().for_each(|e| self.expr(e));
            bodies.into_iter().for_each(|b| self.stmts(b));
        }
    }

    fn expr(&mut self, e: &MirExpr) {
        self.ty(&e.ty);
        if let MirExprKind::Call { callee, args } = &e.kind {
            self.calls.insert(callee.clone());
            for arg in args {
                if let MirArg::Place(p) = arg {
                    self.ty(&p.ty);
                }
            }
        }
        expr_children(e).into_iter().for_each(|c| self.expr(c));
    }

    /// Referenced aggregate names closed transitively over record / variant field types.
    pub fn aggregate_closure(&self, m: &MirModule) -> BTreeSet<String> {
        let mut keep = BTreeSet::new();
        let mut work: Vec<&str> = self.types.iter().map(String::as_str).collect();
        while let Some(name) = work.pop() {
            if !keep.insert(name.to_string()) {
                continue;
            }
            let record_fields = m.records.get(name).into_iter().flat_map(|r| &r.fields);
            let variant_fields = m.choices.get(name).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
            for f in record_fields.chain(variant_fields) {
                aggregate_names(&f.ty, &mut work);
            }
        }
        keep
    }
}

pub(super) fn block_uses_decimal(stmts: &[MirStmt], m: &MirModule) -> bool {
    stmts.iter().any(|s| {
        let declared = match s {
            MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. } => m.contains_decimal(ty),
            _ => false,
        };
        let (exprs, bodies) = stmt_parts(s);
        declared || exprs.into_iter().any(|e| expr_uses_decimal(e, m)) || bodies.into_iter().any(|b| block_uses_decimal(b, m))
    })
}

fn expr_uses_decimal(e: &MirExpr, m: &MirModule) -> bool {
    m.contains_decimal(&e.ty)
        || matches!(&e.kind, MirExprKind::Runtime { symbol, .. } if symbol.starts_with("sal_rt_dec_"))
        || expr_children(e).into_iter().any(|c| expr_uses_decimal(c, m))
}

/// `true` if `body` takes an `asSlice` view of an inline array: the array's address is then
/// stored in the view's base word (so the LLVM backend must not mark pointer parameters
/// `nocapture`).
pub fn body_slices_arrays(body: &[MirStmt]) -> bool {
    body.iter().any(|s| {
        let (exprs, bodies) = stmt_parts(s);
        exprs.into_iter().any(expr_slices_array) || bodies.into_iter().any(body_slices_arrays)
    })
}

/// `true` if any function of `module` takes an `asSlice` view of a `List`: otherwise every
/// `Slice<T>` this module creates is array-backed (`list == 0`), and a backend need not link
/// the runtime's list reads behind `sliceGet`.
pub fn module_slices_lists(module: &MirModule) -> bool {
    module.functions.iter().any(|f| body_slices_lists(&f.body))
}

fn body_slices_lists(body: &[MirStmt]) -> bool {
    body.iter().any(|s| {
        let (exprs, bodies) = stmt_parts(s);
        exprs.into_iter().any(expr_slices_list) || bodies.into_iter().any(body_slices_lists)
    })
}

fn expr_slices_list(e: &MirExpr) -> bool {
    let sliced = matches!(&e.kind, MirExprKind::View { op: ViewOp::AsSlice, args } if args.first().is_some_and(|a| !matches!(a.ty, MirType::Array(..))));
    sliced || expr_children(e).into_iter().any(expr_slices_list)
}

fn expr_slices_array(e: &MirExpr) -> bool {
    let sliced = matches!(&e.kind, MirExprKind::View { op: ViewOp::AsSlice, args } if args.first().is_some_and(|a| matches!(a.ty, MirType::Array(..))));
    sliced || expr_children(e).into_iter().any(expr_slices_array)
}
