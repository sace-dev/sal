//! `SAL-MIR` statements -> Structured Text: `IF` / `WHILE` / `CASE`, `for` ranges as `WHILE`
//! loops that step before the body (so `CONTINUE` always steps), `EXIT` / `CONTINUE`, `TrapIf`
//! as a `SAL_FAULT` raise, aggregate literals stored field by field, and `RETURN`.

#![forbid(unsafe_code)]

use super::st_checked::TARGET;
use super::st_expr::StFn;
use super::super::mir_common::{MirNode, walk_expr};
use super::st_frame::st_field;
use crate::emit::{EmitError, unsupported};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArg, MirArm, MirExpr, MirExprKind, MirPattern, MirStmt, MirType, TRAP_CONTRACT};
use std::fmt::Write as _;

/// `true` if `e` mentions local `name` (used to avoid aliasing in `edit` calls / assigns).
// @sace-calls walk_expr
fn mentions(e: &MirExpr, name: &str) -> bool {
    let mut hit = false;
    walk_expr(e, &mut |node| {
        if let MirNode::Expr(MirExpr { kind, .. }) = node {
            hit |= match kind {
                MirExprKind::Local(l) => l == name,
                MirExprKind::Call { args, .. } => args.iter().any(|a| matches!(a, MirArg::Place(p) if p.local == name)),
                _ => false,
            };
        }
    });
    hit
}

const fn is_aggregate_lit(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Record { .. } | MirExprKind::ArrayLit(_))
}

impl StFn<'_> {
    /// Stores `e` into the ST place `dst`, a record / array literal field by field.
    // @sace-calls expr
    // @sace-calls st_field
    pub fn init_into(&mut self, out: &mut String, ind: usize, dst: &str, e: &MirExpr) -> Result<(), EmitError> {
        match &e.kind {
            MirExprKind::Record { fields, .. } => {
                for (field, value) in fields {
                    self.init_into(out, ind, &format!("{dst}.{}", st_field(field)), value)?;
                }
            }
            MirExprKind::ArrayLit(items) => {
                for (index, value) in items.iter().enumerate() {
                    self.init_into(out, ind, &format!("{dst}[{index}]"), value)?;
                }
            }
            _ => {
                let v = self.expr(out, ind, e)?;
                let _ = writeln!(out, "{}{dst} := {v};", " ".repeat(ind));
            }
        }
        Ok(())
    }

    /// A record / array literal in value position: a fresh temp filled by [`Self::init_into`].
    // @sace-calls temp
    // @sace-calls st_ty
    // @sace-calls init_into
    pub fn aggregate_temp(&mut self, out: &mut String, ind: usize, e: &MirExpr) -> Result<String, EmitError> {
        let temp = self.temp(&self.st_ty(&e.ty)?);
        self.init_into(out, ind, &temp, e)?;
        Ok(temp)
    }

    // @sace-calls stmt
    pub fn block(&mut self, out: &mut String, ind: usize, body: &[MirStmt]) -> Result<(), EmitError> {
        body.iter().try_for_each(|s| self.stmt(out, ind, s))
    }

    /// `arm`'s body, or (no arm matches) a contract fault (code 4) and `RETURN`.
    // @sace-calls block
    fn arm_or_fault(&mut self, out: &mut String, ind: usize, arm: Option<&MirArm>) -> Result<(), EmitError> {
        if let Some(arm) = arm {
            return self.block(out, ind, &arm.body);
        }
        let pad = " ".repeat(ind);
        let _ = writeln!(out, "{pad}SAL_FAULT := TRUE;\n{pad}SAL_FAULT_CODE := 4;\n{pad}RETURN;");
        Ok(())
    }

    /// `CASE` over an integer or tag-only choice (the first wildcard arm becomes `ELSE` and ends
    /// the arms; without one, `ELSE` faults; with no labelled arm before it, its body runs bare,
    /// as IEC forbids a `CASE` without elements), or `IF` / `ELSE` over a `BOOL` (no PLC `CASE`
    /// takes a `BOOL` selector).
    // @sace-calls expr
    // @sace-calls block
    // @sace-calls variant
    // @sace-calls arm_or_fault
    fn case(&mut self, out: &mut String, ind: usize, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), EmitError> {
        if !matches!(scrutinee.ty, MirType::Int(_) | MirType::Bool | MirType::Choice(_)) {
            return Err(unsupported(TARGET, format!("match on `{:?}`", scrutinee.ty)));
        }
        let scr = self.expr(out, ind, scrutinee)?;
        let pad = " ".repeat(ind);
        if scrutinee.ty == MirType::Bool {
            let pick = |v: bool| arms.iter().find(|a| matches!(a.pattern, MirPattern::Wildcard) || a.pattern == MirPattern::Bool(v));
            let _ = writeln!(out, "{pad}IF {scr} THEN");
            self.arm_or_fault(out, ind + 4, pick(true))?;
            let _ = writeln!(out, "{pad}ELSE");
            self.arm_or_fault(out, ind + 4, pick(false))?;
            let _ = writeln!(out, "{pad}END_IF;");
            return Ok(());
        }
        let split = arms.iter().position(|a| matches!(a.pattern, MirPattern::Wildcard));
        let (labelled, wildcard) = split.map_or((arms, None), |i| (&arms[..i], arms.get(i)));
        if labelled.is_empty() {
            return self.arm_or_fault(out, ind, wildcard);
        }
        let _ = writeln!(out, "{pad}CASE {scr} OF");
        for arm in labelled {
            let label = match (&arm.pattern, &scrutinee.ty) {
                (MirPattern::Int(n), _) => n.to_string(),
                (MirPattern::Variant { tag, bindings, .. }, MirType::Choice(choice)) if bindings.is_empty() => self.variant(choice, *tag)?,
                (MirPattern::Variant { name, .. }, _) => return Err(unsupported(TARGET, format!("choice variant `{name}` with payload bindings"))),
                (other, _) => return Err(unsupported(TARGET, format!("pattern `{other:?}` in a CASE"))),
            };
            let _ = writeln!(out, "{pad}    {label}:");
            self.block(out, ind + 8, &arm.body)?;
        }
        let _ = writeln!(out, "{pad}ELSE");
        self.arm_or_fault(out, ind + 4, wildcard)?;
        let _ = writeln!(out, "{pad}END_CASE;");
        Ok(())
    }

    /// `for var in start..end` (bounds evaluated once) as a `WHILE` over a hidden cursor that is
    /// stepped before the body: `cur < hi` guarantees `cur + 1` cannot overflow.
    // @sace-calls operands
    // @sace-calls st_ty
    // @sace-calls temp
    // @sace-calls local
    // @sace-calls block
    fn for_range(&mut self, out: &mut String, ind: usize, var: &str, ty: &MirType, bounds: [&MirExpr; 2], body: &[MirStmt]) -> Result<(), EmitError> {
        let [start, end] = <[String; 2]>::try_from(self.operands(out, ind, &bounds)?).map_err(|_| unsupported(TARGET, "for bounds"))?;
        let st_ty = self.st_ty(ty)?;
        let (cur, hi, var) = (self.temp(&st_ty), self.temp(&st_ty), self.local(var)?);
        let pad = " ".repeat(ind);
        let _ = writeln!(out, "{pad}{cur} := {start};\n{pad}{hi} := {end};\n{pad}WHILE ({cur} < {hi}) DO");
        let _ = writeln!(out, "{pad}    {var} := {cur};\n{pad}    {cur} := {cur} + 1;");
        self.block(out, ind + 4, body)?;
        let _ = writeln!(out, "{pad}END_WHILE;");
        Ok(())
    }

    /// `WHILE c DO`, or `WHILE TRUE DO` + setup + `EXIT` test when `c` hoists calls / checks.
    // @sace-calls expr
    // @sace-calls block
    fn while_loop(&mut self, out: &mut String, ind: usize, cond: &MirExpr, body: &[MirStmt]) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let mut setup = String::new();
        let c = self.expr(&mut setup, ind + 4, cond)?;
        if setup.is_empty() {
            let _ = writeln!(out, "{pad}WHILE {c} DO");
        } else {
            let _ = writeln!(out, "{pad}WHILE TRUE DO");
            out.push_str(&setup);
            let _ = writeln!(out, "{pad}    IF NOT ({c}) THEN EXIT; END_IF;");
        }
        self.block(out, ind + 4, body)?;
        let _ = writeln!(out, "{pad}END_WHILE;");
        Ok(())
    }

    /// `return`: a `Unit` value is only evaluated for its effects; others store the result.
    // @sace-calls expr
    // @sace-calls init_into
    fn ret(&mut self, out: &mut String, ind: usize, value: Option<&MirExpr>) -> Result<(), EmitError> {
        match value {
            Some(e) if self.unit_ret => {
                if !matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_)) {
                    let _ = self.expr(out, ind, e)?;
                }
            }
            Some(e) => {
                let fn_var = self.fn_var.clone();
                self.init_into(out, ind, &fn_var, e)?;
            }
            None => {}
        }
        let _ = writeln!(out, "{}RETURN;", " ".repeat(ind));
        Ok(())
    }

    // @sace-calls case
    // @sace-calls for_range
    // @sace-calls while_loop
    // @sace-calls ret
    // @sace-calls array_set
    // @sace-calls mentions
    // @sace-calls is_aggregate_lit
    // @sace-calls init_into
    // @sace-calls expr
    // @sace-calls local
    // @sace-calls place
    // @sace-calls block
    // @sace-calls elide_stmt
    pub fn stmt(&mut self, out: &mut String, ind: usize, s: &MirStmt) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        match s {
            MirStmt::Let { ty: MirType::Unit, value, .. } | MirStmt::Expr(value) => {
                if !matches!(value.kind, MirExprKind::Zero | MirExprKind::Local(_)) {
                    let _ = self.expr(out, ind, value)?;
                }
            }
            MirStmt::Let { name, value, .. } => {
                let dst = self.local(name)?;
                self.init_into(out, ind, &dst, value)?;
            }
            MirStmt::Assign { place, value } if place.ty == MirType::Unit => {
                let _ = self.expr(out, ind, value)?;
            }
            MirStmt::Assign { place, value } => {
                let dst = self.place(place)?;
                if is_aggregate_lit(value) && !mentions(value, &place.local) {
                    self.init_into(out, ind, &dst, value)?;
                } else {
                    let v = self.expr(out, ind, value)?;
                    let _ = writeln!(out, "{pad}{dst} := {v};");
                }
            }
            MirStmt::If { cond, then_body, else_body } => {
                let c = self.expr(out, ind, cond)?;
                let _ = writeln!(out, "{pad}IF {c} THEN");
                self.block(out, ind + 4, then_body)?;
                if !else_body.is_empty() {
                    let _ = writeln!(out, "{pad}ELSE");
                    self.block(out, ind + 4, else_body)?;
                }
                let _ = writeln!(out, "{pad}END_IF;");
            }
            MirStmt::While { cond, body } => self.while_loop(out, ind, cond, body)?,
            MirStmt::ForRange { var, ty, start, end, body } => self.for_range(out, ind, var, ty, [start, end], body)?,
            MirStmt::Break => {
                let _ = writeln!(out, "{pad}EXIT;");
            }
            MirStmt::Continue => {
                let _ = writeln!(out, "{pad}CONTINUE;");
            }
            MirStmt::ArraySet { place, index, value } => {
                let proved = self.elide_stmt(s, SiteKind::ArrayBounds);
                self.array_set(out, ind, proved, place, index, value)?;
            }
            MirStmt::Match { scrutinee, arms } => self.case(out, ind, scrutinee, arms)?,
            // A certified contract check (its clause and well-definedness proved) is dropped.
            MirStmt::TrapIf { code: TRAP_CONTRACT, .. } if self.elide_stmt(s, SiteKind::Contract) => {}
            MirStmt::TrapIf { cond, code } => {
                let c = self.expr(out, ind, cond)?;
                let _ = writeln!(out, "{pad}IF {c} THEN\n{pad}    SAL_FAULT := TRUE;\n{pad}    SAL_FAULT_CODE := {code};\n{pad}    RETURN;\n{pad}END_IF;");
            }
            MirStmt::Return(value) => self.ret(out, ind, value.as_ref())?,
            MirStmt::Drop(_) => return Err(unsupported(TARGET, "Own<T> drops")),
        }
        Ok(())
    }
}
