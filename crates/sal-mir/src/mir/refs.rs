//! `SAL-MIR` traversal helpers: direct child expressions / bodies of every node, the reachable
//! call and aggregate-type collector used by `--entry` tree-shaking, `Decimal` use scans, and
//! call redirection by node identity.

use super::{MirArg, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirPattern, MirStmt, MirType, ViewOp};
use std::collections::{BTreeMap, BTreeSet};

/// Mutable [`stmt_parts`].
fn stmt_parts_mut(stmt: &mut MirStmt) -> (Vec<&mut MirExpr>, Vec<&mut Vec<MirStmt>>) {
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

// @sace-calls stmt_parts_mut
// @sace-calls redirect_expr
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

// @sace-calls expr_children_mut
fn redirect_expr(e: &mut MirExpr, to: &BTreeMap<usize, String>) -> usize {
    let addr = std::ptr::from_ref::<MirExpr>(e).addr();
    let mut n = 0;
    if let (Some(name), MirExprKind::Call { callee, .. }) = (to.get(&addr), &mut e.kind) {
        callee.clone_from(name);
        n += 1;
    }
    n + expr_children_mut(e).into_iter().map(|c| redirect_expr(c, to)).sum::<usize>()
}

/// Direct sub-expressions of `e` (call `edit` places are not expressions).
pub(super) fn expr_children(e: &MirExpr) -> Vec<&MirExpr> {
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
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    }
}

/// Mutable [`expr_children`].
pub(super) fn expr_children_mut(e: &mut MirExpr) -> Vec<&mut MirExpr> {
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
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter_mut().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter_mut().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    }
}

/// Expressions owned directly by `stmt` and its nested statement bodies.
pub(super) fn stmt_parts(stmt: &MirStmt) -> (Vec<&MirExpr>, Vec<&[MirStmt]>) {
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

/// Calls and aggregate types referenced by reachable `SAL-MIR` code.
#[derive(Debug, Default)]
pub(super) struct TypeRefs {
    pub calls: BTreeSet<String>,
    types: BTreeSet<String>,
}

/// Every record / choice named anywhere inside `ty`, including the type arguments of
/// containers (`Queue<Order>`, `Map<K, Own<R>>`, ...), so tree-shaking keeps them.
// @sace-calls aggregate_names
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
    // @sace-calls aggregate_names
    fn ty(&mut self, ty: &MirType) {
        let mut names = Vec::new();
        aggregate_names(ty, &mut names);
        self.types.extend(names.into_iter().map(str::to_string));
    }

    // @sace-calls stmts
    pub fn visit_function(&mut self, f: &MirFunction) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
        self.stmts(&f.body);
    }

    pub fn visit_extern(&mut self, f: &MirExtern) {
        f.params.iter().for_each(|p| self.ty(&p.ty));
        self.ty(&f.ret);
    }

    // @sace-calls expr
    // @sace-calls stmt_parts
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

    // @sace-calls expr_children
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

    // @sace-calls aggregate_names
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

// @sace-calls expr_uses_decimal
// @sace-calls stmt_parts
// @sace-calls contains_decimal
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

// @sace-calls expr_children
// @sace-calls contains_decimal
fn expr_uses_decimal(e: &MirExpr, m: &MirModule) -> bool {
    m.contains_decimal(&e.ty)
        || matches!(&e.kind, MirExprKind::Runtime { symbol, .. } if symbol.starts_with("sal_rt_dec_"))
        || expr_children(e).into_iter().any(|c| expr_uses_decimal(c, m))
}

// @sace-calls stmt_parts
// @sace-calls expr_slices_array
/// `true` if `body` takes an `asSlice` view of an inline array: the array's address is then
/// stored in the view's base word (so the LLVM backend must not mark pointer parameters
/// `nocapture`).
pub fn body_slices_arrays(body: &[MirStmt]) -> bool {
    body.iter().any(|s| {
        let (exprs, bodies) = stmt_parts(s);
        exprs.into_iter().any(expr_slices_array) || bodies.into_iter().any(body_slices_arrays)
    })
}

// @sace-calls body_slices_lists
/// `true` if any function of `module` takes an `asSlice` view of a `List`: otherwise every
/// `Slice<T>` this module creates is array-backed (`list == 0`), and a backend need not link
/// the runtime's list reads behind `sliceGet`.
pub fn module_slices_lists(module: &MirModule) -> bool {
    module.functions.iter().any(|f| body_slices_lists(&f.body))
}

// @sace-calls stmt_parts
// @sace-calls expr_slices_list
fn body_slices_lists(body: &[MirStmt]) -> bool {
    body.iter().any(|s| {
        let (exprs, bodies) = stmt_parts(s);
        exprs.into_iter().any(expr_slices_list) || bodies.into_iter().any(body_slices_lists)
    })
}

// @sace-calls expr_children
fn expr_slices_list(e: &MirExpr) -> bool {
    let sliced = matches!(&e.kind, MirExprKind::View { op: ViewOp::AsSlice, args } if args.first().is_some_and(|a| !matches!(a.ty, MirType::Array(..))));
    sliced || expr_children(e).into_iter().any(expr_slices_list)
}

// @sace-calls expr_children
fn expr_slices_array(e: &MirExpr) -> bool {
    let sliced = matches!(&e.kind, MirExprKind::View { op: ViewOp::AsSlice, args } if args.first().is_some_and(|a| matches!(a.ty, MirType::Array(..))));
    sliced || expr_children(e).into_iter().any(expr_slices_array)
}
