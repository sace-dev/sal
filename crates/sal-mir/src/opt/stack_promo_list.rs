//! Bounded `List<T>` / `Bytes` stack promotion: a fixed-count builder becomes `Array<T, N>`.
//!
//! A *candidate* is a `let l = listNew()` (`List<T>` of a single-word scalar `T`) or `let l =
//! bytesNew()` at the top level of a function body, the only binding of its name. Every push
//! must be a top-level `listPush(l, v)` / `bytesPush(l, v)` statement, so the length of `l` is a
//! compile-time constant `c` at every program point and the final count `N` (`1..=`
//! [`MAX_PROMO_ELEMS`]) bounds the buffer. Besides those pushes `l` may only be:
//!
//! * read with `listGet` / `bytesGet` at a constant index `0 <= k < c`, or at any index once
//!   `c == N` (the array's own bounds check then traps exactly where the runtime's
//!   `TrapCode::Bounds` does);
//! * measured with `listLength` / `bytesLength` (the constant `c`);
//! * overwritten with a `listSet` / `bytesSet` statement at a constant index `0 <= k < c`, or at
//!   a local / literal index with a local / literal value (guarded `0 <= i < c`: an
//!   out-of-bounds set is a silent no-op on the runtime too).
//!
//! Every other occurrence (a push in a loop or branch, a return, a call argument or `edit`
//! place, any other builtin, a reassignment) keeps the heap value. Promotion turns the `let`
//! into a zeroed `Array<T, N>`, the `k`-th push into `arraySet(l, k, v)`, reads into
//! `arrayGet`, lengths into literals and sets into (guarded) `arraySet`s.

use super::MAX_PROMO_ELEMS;
use crate::mir::refs::{expr_children, expr_children_mut, stmt_parts, stmt_parts_mut};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirPattern, MirPlace, MirStmt, MirType};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// Runtime builtins of one promotable family, `[new, push, get, len, set]`.
const LIST_OPS: [&str; 5] = ["sal_rt_list_new", "sal_rt_list_push", "sal_rt_list_get", "sal_rt_list_len", "sal_rt_list_set"];

const BYTES_OPS: [&str; 5] = ["sal_rt_bytes_new", "sal_rt_bytes_push", "sal_rt_bytes_get", "sal_rt_bytes_len", "sal_rt_bytes_set"];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Op {
    New,
    Push,
    Get,
    Len,
    Set,
}

/// One promotable buffer: its local, element type and final element count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BufferPlan {
    pub(super) name: String,
    elem: MirType,
    ops: &'static [&'static str; 5],
    len: usize,
}

impl BufferPlan {
    fn op(&self, symbol: &str) -> Option<Op> {
        let at = self.ops.iter().position(|s| *s == symbol)?;
        [Op::New, Op::Push, Op::Get, Op::Len, Op::Set].get(at).copied()
    }

    fn array_ty(&self) -> MirType {
        MirType::Array(Box::new(self.elem.clone()), self.len)
    }
}

/// Element type and builtins of a promotable buffer type.
fn family(ty: &MirType) -> Option<(MirType, &'static [&'static str; 5])> {
    match ty {
        MirType::Container(name, args) if name == "List" => match args.as_slice() {
            [elem @ (MirType::Int(_) | MirType::Bool | MirType::Float32 | MirType::Float64)]
                if !matches!(elem, MirType::Int(w) if w.bit_width() > 64) =>
            {
                Some((elem.clone(), &LIST_OPS))
            }
            _ => None,
        },
        MirType::Bytes => Some((MirType::Int(IntWidth::UInt8), &BYTES_OPS)),
        _ => None,
    }
}

// @sace-calls op
/// The candidate buffer `e` passes as the first argument of a runtime call: its name, plan,
/// operation and arguments.
fn buffer_call<'e, 'p>(e: &'e MirExpr, plans: &'p BTreeMap<String, BufferPlan>) -> Option<(&'e str, &'p BufferPlan, Op, &'e [MirExpr])> {
    let MirExprKind::Runtime { symbol, args, .. } = &e.kind else { return None };
    let MirExprKind::Local(name) = &args.first()?.kind else { return None };
    let plan = plans.get(name)?;
    Some((name, plan, plan.op(symbol)?, args))
}

fn const_index(e: &MirExpr) -> Option<i128> {
    if let MirExprKind::Int(k) = e.kind { Some(k) } else { None }
}

/// A local (not a candidate buffer) or literal: safe to evaluate twice.
fn is_simple(e: &MirExpr, plans: &BTreeMap<String, BufferPlan>) -> bool {
    match &e.kind {
        MirExprKind::Local(name) => !plans.contains_key(name),
        MirExprKind::Int(_) | MirExprKind::Bool(_) | MirExprKind::Float(_) => true,
        _ => false,
    }
}

const I64: MirType = MirType::Int(IntWidth::Int64);

/// Candidate scan of one function; `bad` collects buffers that must stay on the heap.
struct BufScan {
    plans: BTreeMap<String, BufferPlan>,
    bad: BTreeSet<String>,
}

// @sace-calls check_expr
// @sace-calls stmt_parts
// @sace-calls family
// @sace-calls count_defs
// @sace-calls check_stmt
// @sace-calls push_of
/// Promotable buffers of `f` (empty when none).
pub(super) fn plan_buffers(f: &MirFunction) -> Vec<BufferPlan> {
    let mut scan = BufScan { plans: BTreeMap::new(), bad: BTreeSet::new() };
    for stmt in &f.body {
        if let MirStmt::Let { name, ty, value: MirExpr { kind: MirExprKind::Runtime { symbol, args, .. }, .. } } = stmt
            && let Some((elem, ops)) = family(ty)
            && args.is_empty()
            && ops[0] == symbol
        {
            let plan = BufferPlan { name: name.clone(), elem, ops, len: 0 };
            if scan.plans.insert(name.clone(), plan).is_some() {
                scan.bad.insert(name.clone());
            }
        }
    }
    if scan.plans.is_empty() {
        return Vec::new();
    }
    let mut defs: BTreeMap<String, usize> = f.params.iter().map(|p| (p.name.clone(), 1)).collect();
    count_defs(&f.body, &mut defs);
    scan.bad.extend(scan.plans.keys().filter(|n| defs.get(*n).copied() != Some(1)).cloned());
    for stmt in &f.body {
        if let Some((name, _)) = push_of(stmt, &scan.plans)
            && let Some(plan) = scan.plans.get_mut(name)
        {
            plan.len += 1;
        }
    }
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for stmt in &f.body {
        if let Some((name, value)) = push_of(stmt, &scan.plans) {
            scan.check_expr(value, &seen);
            if scan.plans.get(name).is_none_or(|p| p.elem != value.ty) {
                scan.bad.insert(name.to_string());
            }
            *seen.entry(name.to_string()).or_default() += 1;
        } else {
            scan.check_stmt(stmt, &seen);
        }
    }
    let bad = scan.bad;
    scan.plans.into_values().filter(|p| !bad.contains(&p.name) && (1..=MAX_PROMO_ELEMS).contains(&p.len)).collect()
}

// @sace-calls buffer_call
/// A top-level `push(l, v)` statement of a candidate `l`: `(l, v)`.
fn push_of<'s>(stmt: &'s MirStmt, plans: &BTreeMap<String, BufferPlan>) -> Option<(&'s str, &'s MirExpr)> {
    let MirStmt::Expr(e) = stmt else { return None };
    match buffer_call(e, plans)? {
        (name, _, Op::Push, [_, value]) => Some((name, value)),
        _ => None,
    }
}

/// Count every binding of each local name (`let`, `for`, `match` payload).
fn count_defs(body: &[MirStmt], defs: &mut BTreeMap<String, usize>) {
    for stmt in body {
        match stmt {
            MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => *defs.entry(name.clone()).or_default() += 1,
            MirStmt::Match { arms, .. } => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            *defs.entry(b.local.clone()).or_default() += 1;
                        }
                    }
                }
            }
            _ => {}
        }
        for nested in stmt_parts(stmt).1 {
            count_defs(nested, defs);
        }
    }
}

impl BufScan {
    // @sace-calls check_expr
    // @sace-calls buffer_call
        // @sace-calls stmt_parts
    // @sace-calls check_set
    fn check_stmt(&mut self, stmt: &MirStmt, seen: &BTreeMap<String, usize>) {
        match stmt {
            MirStmt::Expr(e) if matches!(buffer_call(e, &self.plans), Some((_, _, Op::Set, _))) => {
                self.check_set(e, seen);
                return;
            }
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) if self.plans.contains_key(&place.local) => {
                self.bad.insert(place.local.clone());
            }
            _ => {}
        }
        for e in stmt_parts(stmt).0 {
            self.check_expr(e, seen);
        }
        for nested in stmt_parts(stmt).1 {
            for s in nested {
                self.check_stmt(s, seen);
            }
        }
    }

    // @sace-calls const_index
    // @sace-calls is_simple
    // @sace-calls buffer_call
    /// A `set(l, i, v)` statement: constant in-range index, or simple index and value.
    fn check_set(&mut self, e: &MirExpr, seen: &BTreeMap<String, usize>) {
        let Some((name, plan, _, args)) = buffer_call(e, &self.plans) else { return };
        let c = seen.get(name).copied().unwrap_or(0);
        let ok = match args {
            [_, index, value] if index.ty == I64 && value.ty == plan.elem => match const_index(index) {
                Some(k) => usize::try_from(k).is_ok_and(|k| k < c),
                None => is_simple(index, &self.plans) && is_simple(value, &self.plans),
            },
            _ => false,
        };
        if !ok {
            self.bad.insert(name.to_string());
        }
        for arg in args.iter().skip(1) {
            self.check_expr(arg, seen);
        }
    }

    // @sace-calls const_index
    // @sace-calls buffer_call
    // @sace-calls expr_children
    /// Any expression: candidates may only appear as the buffer of a `get` / `len`.
    fn check_expr(&mut self, e: &MirExpr, seen: &BTreeMap<String, usize>) {
        if let Some((name, plan, op, args)) = buffer_call(e, &self.plans) {
            let c = seen.get(name).copied().unwrap_or(0);
            let ok = match (op, args) {
                (Op::Get, [_, index]) if index.ty == I64 && e.ty == plan.elem => match const_index(index) {
                    Some(k) => usize::try_from(k).is_ok_and(|k| k < c),
                    None => c == plan.len,
                },
                (Op::Len, [_]) => e.ty == I64,
                _ => false,
            };
            if !ok {
                self.bad.insert(name.to_string());
            }
            for arg in args.iter().skip(1) {
                self.check_expr(arg, seen);
            }
            return;
        }
        match &e.kind {
            MirExprKind::Local(name) if self.plans.contains_key(name) => {
                self.bad.insert(name.clone());
            }
            MirExprKind::Call { args, .. } => {
                for arg in args {
                    match arg {
                        MirArg::Value(v) => self.check_expr(v, seen),
                        MirArg::Place(p) => {
                            self.bad.insert(p.local.clone());
                        }
                    }
                }
            }
            _ => {
                for child in expr_children(e) {
                    self.check_expr(child, seen);
                }
            }
        }
    }
}

/// Zero literal of a promotable element type.
fn zero_of(elem: &MirType) -> MirExpr {
    let kind = match elem {
        MirType::Bool => MirExprKind::Bool(false),
        MirType::Float32 | MirType::Float64 => MirExprKind::Float(0.0),
        _ => MirExprKind::Int(0),
    };
    MirExpr::new(elem.clone(), kind)
}

fn int_lit(v: usize, ty: &MirType) -> MirExpr {
    MirExpr::new(ty.clone(), MirExprKind::Int(i128::try_from(v).unwrap_or(i128::MAX)))
}

fn cmp(op: BinOp, lhs: &MirExpr, rhs: MirExpr) -> MirExpr {
    MirExpr::new(MirType::Bool, MirExprKind::Binary { op, lhs: Box::new(lhs.clone()), rhs: Box::new(rhs) })
}

// @sace-calls array_ty
// @sace-calls zero_of
// @sace-calls int_lit
// @sace-calls rewrite_stmt
// @sace-calls push_of
/// Rewrite the buffers of `f` (from [`plan_buffers`]) into stack arrays.
pub(super) fn apply_buffers(f: &mut MirFunction, buffers: &[BufferPlan]) {
    if buffers.is_empty() {
        return;
    }
    let plans: BTreeMap<String, BufferPlan> = buffers.iter().map(|b| (b.name.clone(), b.clone())).collect();
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for stmt in &mut f.body {
        if let MirStmt::Let { name, ty, value } = stmt
            && let Some(plan) = plans.get(name.as_str())
        {
            *ty = plan.array_ty();
            *value = MirExpr::new(plan.array_ty(), MirExprKind::ArrayLit(vec![zero_of(&plan.elem); plan.len]));
            continue;
        }
        if let Some((name, value)) = push_of(stmt, &plans) {
            let (name, mut value) = (name.to_string(), value.clone());
            rewrite_expr(&mut value, &plans, &seen);
            let at = seen.entry(name.clone()).or_default();
            let Some(plan) = plans.get(&name) else { continue };
            let place = MirPlace { local: name, fields: Vec::new(), ty: plan.array_ty() };
            *stmt = MirStmt::ArraySet { place, index: int_lit(*at, &I64), value };
            *at += 1;
            continue;
        }
        rewrite_stmt(stmt, &plans, &seen);
    }
}

// @sace-calls buffer_call
// @sace-calls const_index
// @sace-calls array_ty
// @sace-calls stmt_parts_mut
// @sace-calls rewrite_expr
// @sace-calls cmp
fn rewrite_stmt(stmt: &mut MirStmt, plans: &BTreeMap<String, BufferPlan>, seen: &BTreeMap<String, usize>) {
    if let MirStmt::Expr(e) = stmt
        && let Some((name, plan, Op::Set, [_, index, value])) = buffer_call(e, plans)
    {
        let c = seen.get(name).copied().unwrap_or(0);
        let place = MirPlace { local: name.to_string(), fields: Vec::new(), ty: plan.array_ty() };
        let (mut index, mut value) = (index.clone(), value.clone());
        rewrite_expr(&mut index, plans, seen);
        rewrite_expr(&mut value, plans, seen);
        let guard = const_index(&index).is_none().then(|| (cmp(BinOp::Ge, &index, int_lit(0, &I64)), cmp(BinOp::Lt, &index, int_lit(c, &I64))));
        let set = MirStmt::ArraySet { place, index, value };
        *stmt = match guard {
            None => set,
            Some((lo, hi)) => MirStmt::If {
                cond: lo,
                then_body: vec![MirStmt::If { cond: hi, then_body: vec![set], else_body: Vec::new() }],
                else_body: Vec::new(),
            },
        };
        return;
    }
    let (exprs, bodies) = stmt_parts_mut(stmt);
    for e in exprs {
        rewrite_expr(e, plans, seen);
    }
    for body in bodies {
        for s in body {
            rewrite_stmt(s, plans, seen);
        }
    }
}

// @sace-calls buffer_call
// @sace-calls array_ty
// @sace-calls expr_children_mut
/// `get(l, i)` -> `arrayGet(l, i)`, `len(l)` -> the current constant length.
fn rewrite_expr(e: &mut MirExpr, plans: &BTreeMap<String, BufferPlan>, seen: &BTreeMap<String, usize>) {
    if let Some((name, plan, op, args)) = buffer_call(e, plans) {
        let c = seen.get(name).copied().unwrap_or(0);
        let array = MirExpr::new(plan.array_ty(), MirExprKind::Local(name.to_string()));
        match (op, args) {
            (Op::Get, [_, index]) => {
                let mut index = index.clone();
                rewrite_expr(&mut index, plans, seen);
                e.kind = MirExprKind::ArrayGet { array: Box::new(array), index: Box::new(index) };
            }
            (Op::Len, _) => *e = int_lit(c, &I64),
            _ => {}
        }
        return;
    }
    for child in expr_children_mut(e) {
        rewrite_expr(child, plans, seen);
    }
}
