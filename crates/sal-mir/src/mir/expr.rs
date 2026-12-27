//! Hint-driven expression typing for `SAL-MIR` (mirrors the Cranelift literal and operand
//! typing rules exactly so every backend agrees on widths, signedness, and literal forms).

use super::branch::dead_value;
use super::lower::FnLower;
use super::stmt::lowered_ends;
use super::secret_scrub::SecretQual;
use super::{MirArg, MirError, MirExpr, MirExprKind, MirField, MirPlace, MirType};
use super::ast_helpers::{is_float_lit_expr, is_pure_int_expr};
use super::contracts::old_expr_key;
use sal_core::ast::{BinOp, CallArg, Expr, ParamMode, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;

const INT64: MirType = MirType::Int(IntWidth::Int64);

fn int_lit(n: i128, hint: Option<&MirType>) -> MirExpr {
    match hint {
        Some(MirType::Decimal) => MirExpr::new(MirType::Decimal, MirExprKind::DecLit(n.to_string())),
        Some(MirType::Int(w)) => MirExpr::new(MirType::Int(*w), MirExprKind::Int(n)),
        _ => MirExpr::new(INT64, MirExprKind::Int(n)),
    }
}

fn float_lit(f: f64, raw: &str, hint: Option<&MirType>) -> MirExpr {
    match hint {
        Some(MirType::Decimal) => MirExpr::new(MirType::Decimal, MirExprKind::DecLit(raw.to_string())),
        Some(MirType::Float32) => MirExpr::new(MirType::Float32, MirExprKind::Float(f64::from(f as f32))),
        _ => MirExpr::new(MirType::Float64, MirExprKind::Float(f)),
    }
}

fn cast_supported(src: &MirType, dst: &MirType) -> bool {
    let numeric = |t: &MirType| matches!(t, MirType::Int(_) | MirType::Float32 | MirType::Float64);
    (numeric(src) && numeric(dst))
        || matches!((src, dst), (MirType::Bool, MirType::Int(_)) | (MirType::Int(_), MirType::Bool))
        || (numeric(src) && *dst == MirType::Decimal)
        || (*src == MirType::Decimal && numeric(dst))
        || (!src.is_aggregate() && src.same_layout(dst))
}

impl FnLower<'_, '_> {
    /// Innermost binding of a source name: `(mir local, type)`.
    fn lookup(&self, name: &str) -> Option<&(String, MirType)> {
        self.scopes.iter().rev().find_map(|s| s.get(name))
    }

    // @sace-calls lower_branch_expr
    // @sace-calls read_value
    // @sace-calls lower_array_lit
    // @sace-calls lower_binary
    // @sace-calls lower_call
    // @sace-calls lower_cast
    // @sace-calls lower_unary
    // @sace-calls lower_var
    /// Lower `e` with an optional expected-type `hint` (drives untyped literal typing).
    pub(super) fn lower_expr(&mut self, e: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        match e {
            Expr::IntLit(n, _) => Ok(int_lit(*n, hint)),
            Expr::FloatLit(f, raw, _) => Ok(float_lit(*f, raw, hint)),
            Expr::BoolLit(b, _) => Ok(MirExpr::new(MirType::Bool, MirExprKind::Bool(*b))),
            Expr::StrLit(s, _) => Ok(MirExpr::new(MirType::String, MirExprKind::Str(s.clone()))),
            Expr::Var(name, _) => self.lower_var(name),
            Expr::UnitWrap { expr, unit, .. } => {
                let unit_ty = self.m.tys.units.get(unit).cloned();
                self.lower_expr(expr, unit_ty.as_ref().or(hint))
            }
            Expr::Cast { expr, ty, .. } => self.lower_cast(expr, ty),
            Expr::Unary { op, expr, .. } => self.lower_unary(*op, expr, hint),
            Expr::Binary { op, lhs, rhs, .. } => self.lower_binary(*op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => {
                let base = self.lower_expr(base, None)?;
                let base = self.read_value(base);
                let Some(f) = self.m.tys.record_field(&base.ty, field) else {
                    return self.err(format!("unsupported field access `.{field}` on {:?}", base.ty));
                };
                let ty = f.ty.clone();
                Ok(MirExpr::new(ty, MirExprKind::Field { base: Box::new(base), field: field.clone() }))
            }
            // @sace-calls lower_quantifier
            Expr::Call { callee, args, .. } if matches!(callee.as_str(), "$spec.forall" | "$spec.exists") => {
                self.lower_quantifier(callee == "$spec.forall", args)
            }
            Expr::Call { callee, args, type_args, .. } => self.lower_call(callee, args, type_args, hint),
            Expr::Old { expr: inner, .. } => {
                if inner.is_untyped_numeric() {
                    // `old(1)`: a literal is its own snapshot; type it with the use-site hint.
                    self.lower_expr(inner, hint)
                } else if let Some((name, ty)) = self.old_slots.get(&old_expr_key(e)) {
                    Ok(MirExpr::new(ty.clone(), MirExprKind::Local(name.clone())))
                } else if self.in_old_capture {
                    self.lower_expr(inner, hint)
                } else {
                    self.err("`old(...)` is only valid inside `ensures` contracts")
                }
            }
            Expr::MethodCall { .. } | Expr::Try { .. } | Expr::Unsafe { .. } => {
                self.err("method calls and `?` are unsupported in SAL-MIR lowering")
            }
            Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } => self.lower_branch_expr(e, hint),
            // @sace-calls lower_array_repeat
            Expr::ArrayLit { elements, repeat: Some(count), .. } => match elements.as_slice() {
                [value] => self.lower_array_repeat(value, *count, hint),
                _ => self.err("`[value; count]` holds exactly one value"),
            },
            Expr::ArrayLit { elements, .. } => self.lower_array_lit(elements, hint),
            Expr::Closure { .. } | Expr::CallExpr { .. } => self.err("closures are unsupported in SAL-MIR lowering"),
        }
    }

    fn lower_var(&self, name: &str) -> Result<MirExpr, MirError> {
        if let Some((local, ty)) = self.lookup(name) {
            return Ok(MirExpr::new(ty.clone(), MirExprKind::Local(local.clone())));
        }
        if let Some((choice, idx)) = self.m.variants.get(name) {
            let tag = self.m.tys.choices.get(choice).and_then(|c| c.variants.get(*idx)).map_or(0, |v| v.tag);
            let kind = MirExprKind::Variant { choice: choice.clone(), tag, fields: Vec::new() };
            return Ok(MirExpr::new(MirType::Choice(choice.clone()), kind));
        }
        if matches!(name, "Unit" | "$unit") {
            return Ok(MirExpr::new(MirType::Unit, MirExprKind::Zero));
        }
        self.err(format!("unknown value `{name}`"))
    }

    /// Lower an assignable / `edit` place rooted at a local.
    pub(super) fn lower_place(&mut self, e: &Expr) -> Result<MirPlace, MirError> {
        match e {
            Expr::Var(name, _) => match self.lookup(name) {
                Some((local, ty)) => Ok(MirPlace { local: local.clone(), fields: Vec::new(), ty: ty.clone() }),
                None => self.err(format!("cannot use unknown `{name}` as a place")),
            },
            Expr::FieldAccess { base, field, .. } => {
                let mut place = self.lower_place(base)?;
                let Some(f) = self.m.tys.record_field(&place.ty, field) else {
                    return self.err(format!("place has no field `.{field}`"));
                };
                place.ty = f.ty.clone();
                place.fields.push(field.clone());
                Ok(place)
            }
            Expr::Call { callee, .. } if matches!(callee.as_str(), "asEditSlice" | "subSliceEdit") => {
                let view = self.lower_expr(e, None)?;
                let ty = view.ty.clone();
                let local = self.fresh("$view");
                let stmt = self.spill_stmt(&local, view);
                self.pre.push(stmt);
                Ok(MirPlace { local, fields: Vec::new(), ty })
            }
            _ => self.err("expression is not an assignable place"),
        }
    }

    // @sace-calls spill_exprs
    // @sace-calls typed_arg
    // @sace-calls hold_sibling
    // @sace-calls adopt_siblings
    /// Constructor fields, left to right; every owning field but the last is held in a `$sib`
    /// slot until the node is built (dropped if a later field exits early).
    // @sace-calls guard_ctor_field
    fn ctor_fields(&mut self, owner: &str, decl: &[MirField], args: &[CallArg]) -> Result<Vec<(String, MirExpr)>, MirError> {
        let mut out = Vec::with_capacity(args.len());
        let mut held = Vec::new();
        for (idx, arg) in args.iter().enumerate() {
            let field = match &arg.name {
                Some(n) => decl.iter().find(|f| f.name == *n),
                None => decl.get(idx),
            };
            let Some(field) = field else {
                return self.err(format!("`{owner}` has no field #{idx} / `{:?}`", arg.name));
            };
            let mark = self.pre.len();
            let value = self.typed_arg(arg, &field.ty, &format!("field `{owner}.{}`", field.name), true)?;
            let value = self.guard_ctor_field(owner, &field.name, value, &arg.expr)?;
            self.spill_exprs(mark, out.iter_mut().map(|(_, v)| v));
            let value = if idx + 1 < args.len() { self.hold_sibling(value, &mut held) } else { value };
            out.push((field.name.clone(), value));
        }
        self.adopt_siblings(&held);
        Ok(out)
    }

    // @sace-calls lower_intrinsic
    // @sace-calls lower_float_math
    // @sace-calls spill_exprs
    // @sace-calls lower_builtin
    // @sace-calls lower_poly
    // @sace-calls typed_arg
    // @sace-calls hold_sibling
    // @sace-calls adopt_siblings
    // @sace-calls secret_read
    // @sace-calls expr_qual
    // @sace-calls qual
    fn lower_call(&mut self, callee: &str, args: &[CallArg], type_args: &[TypeExpr], hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let m = self.m;
        if let Some(rec) = m.tys.records.get(callee) {
            let fields = self.ctor_fields(callee, &rec.fields, args)?;
            let kind = MirExprKind::Record { name: callee.to_string(), fields };
            return Ok(MirExpr::new(MirType::Record(callee.to_string()), kind));
        }
        if let Some((choice, idx)) = m.variants.get(callee) {
            let Some(v) = m.tys.choices.get(choice).and_then(|c| c.variants.get(*idx)) else {
                return self.err(format!("unknown variant `{callee}`"));
            };
            if args.len() != v.fields.len() {
                return self.err(format!("variant `{callee}` expects {} field(s), got {}", v.fields.len(), args.len()));
            }
            let fields = self.ctor_fields(callee, &v.fields, args)?;
            let kind = MirExprKind::Variant { choice: choice.clone(), tag: v.tag, fields };
            return Ok(MirExpr::new(MirType::Choice(choice.clone()), kind));
        }
        let sig = m.fns.get(callee).map(|f| &f.sig).or_else(|| m.externs.get(callee).copied());
        if let Some(sig) = sig {
            if args.len() != sig.params.len() {
                return self.err(format!("`{callee}` expects {} arg(s), got {}", sig.params.len(), args.len()));
            }
            let mut mir_args = Vec::with_capacity(args.len());
            let mut held = Vec::new();
            for (idx, (arg, param)) in args.iter().zip(&sig.params).enumerate() {
                let pty = m.resolve(&param.ty);
                let what = format!("argument `{}` of `{callee}`", param.name);
                let mark = self.pre.len();
                let arg = if param.mode == ParamMode::Edit {
                    let place = self.lower_place(&arg.expr)?;
                    if !place.ty.same_layout(&pty) {
                        return self.err(format!("{what}: `edit` place type mismatch"));
                    }
                    // @sace-calls note_edit_place_alias
                    self.note_edit_place_alias(&place, &param.ty);
                    MirArg::Place(place)
                } else {
                    let take = param.mode == ParamMode::Take;
                    let v = self.typed_arg(arg, &pty, &what, take)?;
                    // A fresh secret `read` argument is scrubbed by the caller (a `take` one by the callee).
                    let v = if take {
                        v
                    } else {
                        let q = Some(m.qual(&param.ty)).filter(SecretQual::has_secret).unwrap_or_else(|| self.expr_qual(&v));
                        self.secret_read(v, &q)
                    };
                    MirArg::Value(if take && idx + 1 < args.len() { self.hold_sibling(v, &mut held) } else { v })
                };
                let earlier = mir_args.iter_mut().filter_map(|a| match a {
                    MirArg::Value(v) => Some(v),
                    MirArg::Place(_) => None,
                });
                self.spill_exprs(mark, earlier);
                mir_args.push(arg);
            }
            self.adopt_siblings(&held);
            let kind = MirExprKind::Call { callee: callee.to_string(), args: mir_args };
            return Ok(MirExpr::new(m.resolve(&sig.ret), kind));
        }
        if let Some(v) = self.lower_poly(callee, args, hint)? {
            return Ok(v);
        }
        if let Some(v) = self.lower_intrinsic(callee, args, hint)? {
            return Ok(v);
        }
        if let Some(v) = self.lower_float_math(callee, args)? {
            return Ok(v);
        }
        self.lower_builtin(callee, args, type_args, hint)
    }

    // @sace-calls lower_bit_not
    fn lower_unary(&mut self, op: UnaryOp, operand: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        if op == UnaryOp::BitNot {
            return self.lower_bit_not(operand, hint);
        }
        if op == UnaryOp::Not {
            let v = self.lower_expr(operand, None)?;
            if v.ty.is_aggregate() || matches!(v.ty, MirType::Float32 | MirType::Float64) {
                return self.err(format!("`not` expects Bool/Int, got {:?}", v.ty));
            }
            return Ok(MirExpr::new(MirType::Bool, MirExprKind::Unary { op, operand: Box::new(v) }));
        }
        if let Expr::IntLit(n, _) = operand {
            let Some(neg) = n.checked_neg() else {
                return self.err("negating integer literal overflows");
            };
            match hint {
                Some(MirType::Decimal) => return Ok(int_lit(neg, hint)),
                None | Some(MirType::Int(_)) => {
                    let w = hint.and_then(MirType::int_width).unwrap_or(IntWidth::Int64);
                    if !w.in_range(neg) {
                        return self.err(format!("integer literal `{neg}` is out of range for `{w:?}`"));
                    }
                    return Ok(MirExpr::new(MirType::Int(w), MirExprKind::Int(neg)));
                }
                _ => {}
            }
        }
        if let (Expr::FloatLit(_, raw, _), Some(MirType::Decimal)) = (operand, hint) {
            return Ok(MirExpr::new(MirType::Decimal, MirExprKind::DecLit(format!("-{raw}"))));
        }
        let v = self.lower_expr(operand, hint)?;
        match v.ty {
            MirType::Decimal | MirType::Float32 | MirType::Float64 => {}
            MirType::Int(w) if w.is_signed() => {}
            ref other => return self.err(format!("cannot negate {other:?}")),
        }
        Ok(MirExpr::new(v.ty.clone(), MirExprKind::Unary { op, operand: Box::new(v) }))
    }

    // @sace-calls lower_logical
    // @sace-calls spill_at
    // @sace-calls bitwise_binary
    // @sace-calls dead_value
    // @sace-calls lowered_ends
    /// Binary operator; an operand whose preamble already diverged (`Never`) ends lowering
    /// with a dead placeholder, since the operator itself is unreachable.
    fn lower_binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.lower_logical(op, lhs, rhs);
        }
        let arith = matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem);
        let op_hint = if arith { hint } else if op.is_bitwise() { hint.filter(|t| matches!(t, MirType::Int(_))) } else { None };
        let dead = if arith || op.is_bitwise() { hint } else { Some(&MirType::Bool) };
        let swap = op_hint.is_none() && lhs.is_untyped_numeric() && !rhs.is_untyped_numeric();
        let (first, second) = if swap { (rhs, lhs) } else { (lhs, rhs) };
        let x = self.lower_expr(first, op_hint)?;
        if lowered_ends(&self.pre) {
            return Ok(dead_value(dead));
        }
        let mark = self.pre.len();
        let y = self.lower_expr(second, Some(&x.ty))?;
        if lowered_ends(&self.pre) {
            return Ok(dead_value(dead));
        }
        let x = self.spill_at(mark, x);
        let (l, r) = if swap { (y, x) } else { (x, y) };
        if op == BinOp::Add && l.ty == MirType::String && r.ty == MirType::String {
            return Ok(MirExpr::new(
                MirType::String,
                MirExprKind::Call {
                    callee: "stringConcat".to_string(),
                    args: vec![MirArg::Value(l), MirArg::Value(r)],
                },
            ));
        }
        if op.is_bitwise() {
            return self.bitwise_binary(op, l, r);
        }
        if l.ty.is_aggregate() || !l.ty.same_layout(&r.ty) {
            return self.err(format!("binary `{op}` operand type mismatch: {:?} vs {:?}", l.ty, r.ty));
        }
        let ty = match (&l.ty, arith) {
            (_, false) => MirType::Bool,
            (MirType::Decimal, true) if matches!(op, BinOp::Div | BinOp::Rem) => {
                return self.err(format!("operator `{op}` is unsupported on Decimal"));
            }
            (MirType::Float32 | MirType::Float64, true) if op == BinOp::Rem => {
                return self.err(format!("operator `{op}` is unsupported on Float"));
            }
            (MirType::Int(_) | MirType::Decimal | MirType::Float32 | MirType::Float64, true) => l.ty.clone(),
            (_, true) => INT64,
        };
        Ok(MirExpr::new(ty, MirExprKind::Binary { op, lhs: Box::new(l), rhs: Box::new(r) }))
    }

    // @sace-calls guard_expr_pre
    fn lower_cast(&mut self, e: &Expr, target: &TypeExpr) -> Result<MirExpr, MirError> {
        let dst = self.m.resolve(target);
        let direct = match &dst {
            MirType::Int(w) => e.integer_literal().is_some_and(|n| w.in_range(n)),
            MirType::Float32 | MirType::Float64 => is_float_lit_expr(e),
            MirType::Decimal => is_pure_int_expr(e) || is_float_lit_expr(e),
            _ => false,
        };
        let v = self.lower_expr(e, direct.then_some(&dst))?;
        let cast = if v.ty == dst {
            v
        } else if !cast_supported(&v.ty, &dst) {
            return self.err(format!("unsupported cast from {:?} to {dst:?}", v.ty));
        } else {
            MirExpr::new(dst, MirExprKind::Cast(Box::new(v)))
        };
        self.guard_expr_pre(cast, target, e)
    }
}
