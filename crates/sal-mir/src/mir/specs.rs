//! Contract computations use ordinary structured MIR. Reserved temporary
//! names identify binders in the functional view; SAL names cannot use '$'.

use super::lower::{FnLower, not};
use super::{MirError, MirExpr, MirExprKind, MirPlace, MirStmt, MirType, TRAP_CONTRACT};
use sal_core::ast::{BinOp, CallArg, Expr, Stmt};
use std::collections::BTreeMap;

fn boolean(value: bool) -> MirExpr {
    MirExpr::new(MirType::Bool, MirExprKind::Bool(value))
}

fn test(op: BinOp, lhs: MirExpr, rhs: MirExpr) -> MirExpr {
    MirExpr::new(MirType::Bool, MirExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

fn store(local: String, value: MirExpr) -> MirStmt {
    let place = MirPlace { local, fields: vec![], ty: value.ty.clone() };
    MirStmt::Assign { place, value }
}

impl FnLower<'_, '_> {
    pub(super) fn lower_quantifier(&mut self, all: bool, args: &[CallArg]) -> Result<MirExpr, MirError> {
        let [lo, hi, pred] = args else { return self.err("invalid quantifier") };
        let Some(index) = pred.name.as_deref() else { return self.err("missing quantifier binder") };
        let swap = lo.expr.is_untyped_numeric() && !hi.expr.is_untyped_numeric();
        let (first, second) = if swap { (hi, lo) } else { (lo, hi) };
        let x = self.lower_expr(&first.expr, None)?;
        let mark = self.pre.len();
        let y = self.lower_expr(&second.expr, Some(&x.ty))?;
        let x = self.spill_at(mark, x);
        let (start, end) = if swap { (y, x) } else { (x, y) };
        let ty = start.ty.clone();
        let name = self.fresh(if all { "$forall" } else { "$exists" });
        let flag = MirExpr::new(MirType::Bool, MirExprKind::Local(name.clone()));
        self.pre.push(MirStmt::Let { name: name.clone(), ty: MirType::Bool, value: boolean(all) });
        let outer = std::mem::take(&mut self.pre);
        let hoisted = std::mem::take(&mut self.hoisted);
        self.scopes.push(BTreeMap::new());
        let var = self.bind(index, ty.clone());
        let value = self.lower_cond(&pred.expr)?;
        let mut body = Vec::new();
        self.flush(&mut body);
        body.push(store(name, value));
        self.close_scope(&mut body);
        let cond = if all { not(flag.clone()) } else { flag.clone() };
        body.push(MirStmt::If { cond, then_body: vec![MirStmt::Break], else_body: vec![] });
        self.pre = outer;
        self.hoisted = hoisted;
        self.pre.push(MirStmt::ForRange { var, ty, start, end, body });
        Ok(flag)
    }

    /// A while head runs even for the final failed guard and after continue.
    /// Measures run only after entry, never on the failed guard.
    pub(super) fn lower_clauses<'a>(&mut self, mut body: &'a [Stmt], init: &mut Vec<MirStmt>, invariants: &mut Vec<MirStmt>, measures: &mut Vec<MirStmt>) -> Result<&'a [Stmt], MirError> {
        while let [Stmt::Expr { expr: Expr::Call { callee, args, .. }, .. }, rest @ ..] = body {
            if !matches!(callee.as_str(), "$spec.invariant" | "$spec.decreases") { break; }
            let [arg] = args.as_slice() else { return self.err("invalid loop clause") };
            let value = self.lower_expr(&arg.expr, None)?;
            let head = if callee == "$spec.invariant" { &mut *invariants } else { &mut *measures };
            self.flush(head);
            let ty = value.ty.clone();
            let name = self.fresh(callee);
            head.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value });
            let current = MirExpr::new(ty.clone(), MirExprKind::Local(name));
            if callee == "$spec.invariant" {
                head.push(MirStmt::TrapIf { cond: not(current), code: TRAP_CONTRACT });
            } else {
                let seen = self.fresh("$seen");
                let prev = self.fresh("$prev");
                let zero = MirExpr::new(ty.clone(), MirExprKind::Int(0));
                init.push(MirStmt::Let { name: seen.clone(), ty: MirType::Bool, value: boolean(false) });
                init.push(MirStmt::Let { name: prev.clone(), ty: ty.clone(), value: zero.clone() });
                let negative = test(BinOp::Lt, current.clone(), zero);
                let stalled = test(BinOp::Ge, current.clone(), MirExpr::new(ty, MirExprKind::Local(prev.clone())));
                let visited = MirExpr::new(MirType::Bool, MirExprKind::Local(seen.clone()));
                let cond = test(BinOp::Or, negative, test(BinOp::And, visited, stalled));
                head.push(MirStmt::TrapIf { cond, code: TRAP_CONTRACT });
                head.push(store(prev, current));
                head.push(store(seen, boolean(true)));
            }
            body = rest;
        }
        Ok(body)
    }
}
