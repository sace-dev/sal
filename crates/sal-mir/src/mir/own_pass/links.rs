//! Per-function alias groups of [`super::apply_direct_ownership`]: an over-approximation of
//! every local that may hold the same runtime handle without an `rc` bump. Flow-insensitive
//! union-find over plain copies, field / slot / pattern loads and stores, call arguments and
//! results, and handle parameters (which may alias each other at the call site).

use super::{Op, classify, may_hold};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirPattern, MirStmt};
use std::collections::BTreeMap;

/// Union-find over local names (`child -> parent`; a root has no entry).
#[derive(Debug, Default)]
pub(super) struct Links {
    parent: BTreeMap<String, String>,
}

impl Links {
    // @sace-calls may_hold
    // @sace-calls union_all
    // @sace-calls stmts
    /// Alias groups of `func`.
    pub(super) fn collect(func: &MirFunction) -> Self {
        let mut links = Self::default();
        let params: Vec<String> = func.params.iter().filter(|p| may_hold(&p.ty)).map(|p| p.name.clone()).collect();
        links.union_all(&params);
        links.stmts(&func.body);
        links
    }

    fn root(&self, name: &str) -> String {
        let mut cur = name;
        while let Some(next) = self.parent.get(cur) {
            cur = next;
        }
        cur.to_string()
    }

    // @sace-calls root
    fn union_all(&mut self, names: &[String]) {
        for pair in names.windows(2) {
            if let [a, b] = pair {
                let (ra, rb) = (self.root(a), self.root(b));
                if ra != rb {
                    self.parent.insert(ra, rb);
                }
            }
        }
    }

    // @sace-calls root
    /// Every local in the group of `name` (itself included).
    pub(super) fn members(&self, name: &str) -> Vec<String> {
        let root = self.root(name);
        let mut out: Vec<String> = self.parent.keys().filter(|k| self.root(k) == root).cloned().collect();
        out.push(root);
        out
    }

    // @sace-calls members
    /// No other local may hold `name`'s handle.
    pub(super) fn alone(&self, name: &str) -> bool {
        self.members(name).len() == 1
    }

    // @sace-calls may_hold
    // @sace-calls bind
    // @sace-calls expr
    // @sace-calls union_all
    // @sace-calls handle_locals
    fn stmts(&mut self, stmts: &[MirStmt]) {
        for stmt in stmts {
            match stmt {
                MirStmt::Let { name, ty, value } => self.bind(name, may_hold(ty), value),
                MirStmt::Assign { place, value } => {
                    self.bind(&place.local, may_hold(&place.ty) || !place.fields.is_empty(), value);
                }
                MirStmt::If { cond, then_body, else_body } => {
                    self.expr(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                MirStmt::While { cond, body } => {
                    self.expr(cond);
                    self.stmts(body);
                }
                MirStmt::ForRange { start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.stmts(body);
                }
                MirStmt::ArraySet { place, index, value } => {
                    self.expr(index);
                    self.bind(&place.local, true, value);
                }
                MirStmt::Match { scrutinee, arms } => {
                    self.expr(scrutinee);
                    for arm in arms {
                        let mut group = Vec::new();
                        handle_locals(scrutinee, &mut group);
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            group.extend(bindings.iter().filter(|b| may_hold(&b.ty)).map(|b| b.local.clone()));
                        }
                        self.union_all(&group);
                        self.stmts(&arm.body);
                    }
                }
                MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => self.expr(e),
                MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
            }
        }
    }

    // @sace-calls expr
    // @sace-calls classify
    // @sace-calls handle_locals
    // @sace-calls union_all
    /// `dest` (if it may hold a handle) joins the group of every handle `value` may yield,
    /// unless `value` is a fresh allocation or an `rc`-bumping clone.
    fn bind(&mut self, dest: &str, dest_holds: bool, value: &MirExpr) {
        self.expr(value);
        let fresh = matches!(&value.kind, MirExprKind::Runtime { symbol, .. } if matches!(classify(symbol), Some(Op::Fresh | Op::Copy)));
        if dest_holds && !fresh {
            let mut group = vec![dest.to_string()];
            handle_locals(value, &mut group);
            self.union_all(&group);
        }
    }

    // @sace-calls handle_locals
    // @sace-calls union_all
    // @sace-calls children
    /// Every runtime op / call groups the handles among its arguments (a store, or an aliasing callee).
    fn expr(&mut self, e: &MirExpr) {
        let mut group = Vec::new();
        match &e.kind {
            MirExprKind::Runtime { args, .. } => {
                for arg in args {
                    handle_locals(arg, &mut group);
                }
            }
            MirExprKind::Call { args, .. } => {
                for arg in args {
                    arg_locals(arg, &mut group);
                }
            }
            _ => {}
        }
        self.union_all(&group);
        for child in children(e) {
            self.expr(child);
        }
    }
}

// @sace-calls handle_locals
/// Handle-holding locals a call argument passes (an `edit` place always counts).
fn arg_locals(arg: &MirArg, out: &mut Vec<String>) {
    match arg {
        MirArg::Place(place) => out.push(place.local.clone()),
        MirArg::Value(value) => handle_locals(value, out),
    }
}

// @sace-calls may_hold
// @sace-calls arg_locals
// @sace-calls children
/// Locals whose handle the value of `e` may carry (a scalar-typed value carries none).
pub(super) fn handle_locals(e: &MirExpr, out: &mut Vec<String>) {
    if !may_hold(&e.ty) {
        return;
    }
    match &e.kind {
        MirExprKind::Local(name) => out.push(name.clone()),
        MirExprKind::Call { args, .. } => {
            for arg in args {
                arg_locals(arg, out);
            }
        }
        _ => {
            for child in children(e) {
                handle_locals(child, out);
            }
        }
    }
}

/// Direct sub-expressions of `e` (call `Place` arguments are not expressions).
fn children(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_)
        | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x)
        | MirExprKind::OwnNew(x) | MirExprKind::DeepClone(x) | MirExprKind::Unbox { boxed: x, .. } => vec![x.as_ref()],
        MirExprKind::Binary { lhs, rhs, .. } | MirExprKind::Wrapping { lhs, rhs, .. } | MirExprKind::Rotate { value: lhs, count: rhs, .. }
        | MirExprKind::ArrayGet { array: lhs, index: rhs } => vec![lhs.as_ref(), rhs.as_ref()],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::View { args, .. } | MirExprKind::ArrayLit(args) => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, f)| f).collect(),
    }
}
