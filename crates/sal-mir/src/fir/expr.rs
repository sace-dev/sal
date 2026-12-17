//! `SAL-MIR` expressions -> `FIR`: operands are bound in evaluation order (A-normal form) so
//! every [`FirExpr::Check`] sits exactly where the executable code would trap.

use super::lower::{FnCx, internal, unsupported};
use super::{FaultKind, FirBind, FirCmp, FirError, FirExpr, FirLit, FirPrim, FirType, FirVar};
use crate::mir::sites::{SiteKind, cast_can_fault, site_addr};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType, ViewOp};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// MIR local -> its current `FIR` variable and type.
pub(super) type Env = BTreeMap<String, (FirVar, FirType)>;

enum BItem {
    Let(Vec<FirBind>, FirExpr),
    Check(super::SiteId, FirExpr, FaultKind),
}

/// Pending bindings and checks, in evaluation order, wrapped around a final expression.
#[derive(Default)]
pub(super) struct Builder {
    items: Vec<BItem>,
}

impl Builder {
    pub(super) fn push_let(&mut self, binds: Vec<FirBind>, value: FirExpr) {
        self.items.push(BItem::Let(binds, value));
    }

    pub(super) fn wrap(self, tail: FirExpr) -> FirExpr {
        self.items.into_iter().rev().fold(tail, |body, item| match item {
            BItem::Let(binds, value) => FirExpr::Let { binds, value: Box::new(value), body: Box::new(body) },
            BItem::Check(site, cond, fault) => FirExpr::Check { site, cond: Box::new(cond), fault, then: Box::new(body) },
        })
    }

    // @sace-calls push_let
    // @sace-calls fresh
    /// `value` itself when it is a variable or literal, else a fresh variable bound to it.
    pub(super) fn atom(&mut self, cx: &mut FnCx<'_>, value: FirExpr, ty: FirType, hint: &str) -> FirExpr {
        if matches!(value, FirExpr::Var(_) | FirExpr::Lit(_)) {
            return value;
        }
        let bind = cx.fresh(ty, hint);
        let var = bind.var;
        self.push_let(vec![bind], value);
        FirExpr::Var(var)
    }
}

// @sace-calls fir_seq_type
// @sace-calls fir_own_type
/// The `FIR` type of a `SAL-MIR` type, or the unsupported feature it needs.
pub(super) fn fir_type(ty: &MirType) -> Result<FirType, String> {
    Ok(match ty {
        MirType::Unit => FirType::Unit,
        MirType::Bool => FirType::Bool,
        MirType::Int(w) => FirType::Int(*w),
        MirType::Record(n) => FirType::Record(n.clone()),
        MirType::Choice(n) => FirType::Choice(n.clone()),
        MirType::Array(e, n) => FirType::Array(Box::new(fir_type(e)?), *n),
        MirType::Slice(e) => FirType::Slice(Box::new(fir_type(e)?)),
        MirType::Float32 | MirType::Float64 => return Err("floating-point values".to_string()),
        MirType::Decimal => FirType::Decimal,
        MirType::String | MirType::Bytes | MirType::Container(..) => super::seq::fir_seq_type(ty)?,
        MirType::StrSlice => return Err("`StrSlice` string views".to_string()),
        MirType::Own(inner) => super::adt::fir_own_type(inner)?,
        MirType::Handle => return Err("opaque runtime handles".to_string()),
    })
}

fn prim(op: FirPrim, args: Vec<FirExpr>) -> FirExpr { FirExpr::Prim { op, args } }

// @sace-calls unsupported
fn int_width(cx: &FnCx<'_>, ty: &MirType) -> Result<IntWidth, FirError> {
    ty.int_width().ok_or_else(|| unsupported(&cx.fn_name, format!("arithmetic on {ty:?}")))
}

impl FnCx<'_> {
    // @sace-calls internal
    // @sace-calls lookup
    /// Pushes the check of site `(addr, kind, sub)` that `cond` holds.
    pub(super) fn fir_check(&mut self, b: &mut Builder, addr: usize, kind: SiteKind, sub: u32, cond: FirExpr) -> Result<(), FirError> {
        let site = self.sites.lookup((addr, kind, sub)).ok_or_else(|| internal(&self.fn_name, format!("no {kind:?} site numbered here")))?;
        b.items.push(BItem::Check(site, cond, crate::trap::TrapCode::of_site(kind)));
        Ok(())
    }

    // @sace-calls internal
    /// Reads `place` (a local or a field path) from `env`.
    pub(super) fn fir_read_place(&self, place: &MirPlace, env: &Env) -> Result<FirExpr, FirError> {
        let (var, _) = env.get(&place.local).ok_or_else(|| internal(&self.fn_name, format!("local `{}` unbound", place.local)))?;
        Ok(place.fields.iter().fold(FirExpr::Var(*var), |base, field| FirExpr::Field { base: Box::new(base), field: field.clone() }))
    }

    // @sace-calls internal
    // @sace-calls fresh
    // @sace-calls push_let
    // @sace-calls write_back_view
    /// Binds a new version of `place.local` holding `value` written at `place`'s field path.
    pub(super) fn fir_assign_place(&mut self, place: &MirPlace, value: FirExpr, b: &mut Builder, env: &mut Env) -> Result<(), FirError> {
        let ty = match env.get(&place.local) {
            Some((_, ty)) => ty.clone(),
            None if place.fields.is_empty() => self.ty(&place.ty)?,
            None => return Err(internal(&self.fn_name, format!("field write to unbound local `{}`", place.local))),
        };
        let new = if place.fields.is_empty() {
            value
        } else {
            let (var, _) = env.get(&place.local).ok_or_else(|| internal(&self.fn_name, "unbound place"))?;
            fir_with_path(FirExpr::Var(*var), &place.fields, value)
        };
        let bind = self.fresh(ty, &place.local);
        env.insert(place.local.clone(), (bind.var, bind.ty.clone()));
        let updated = bind.var;
        b.push_let(vec![bind], new);
        self.write_back_view(&place.local, updated, b, env)
    }

    // @sace-calls fir_parts
    // @sace-calls internal
    // @sace-calls site_addr
    // @sace-calls unsupported
    // @sace-calls fir_binary
    // @sace-calls fir_call
    // @sace-calls fir_cast
    // @sace-calls fir_view
    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls fir_dec_lit
    // @sace-calls fir_dec_neg
    // @sace-calls fir_str_lit
    // @sace-calls fir_seq_runtime
    // @sace-calls fir_zero
    // @sace-calls fir_own_expr
    /// Lowers `e`, pushing its operand bindings and checks onto `b`.
    pub(super) fn fir_lower_expr(&mut self, e: &MirExpr, b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        Ok(match &e.kind {
            MirExprKind::Int(n) => match &e.ty {
                MirType::Int(w) => FirExpr::Lit(FirLit::Int(*n, *w)),
                MirType::Bool => FirExpr::Lit(FirLit::Bool(*n != 0)),
                other => return Err(unsupported(&self.fn_name, format!("an integer literal of type {other:?}"))),
            },
            MirExprKind::Bool(v) => FirExpr::Lit(FirLit::Bool(*v)),
            MirExprKind::Float(_) | MirExprKind::FloatMath { .. } => return Err(unsupported(&self.fn_name, "floating-point values")),
            MirExprKind::Str(text) => self.fir_str_lit(text)?,
            MirExprKind::DecLit(text) => self.fir_dec_lit(text)?,
            MirExprKind::Zero => self.fir_zero(&e.ty)?,
            MirExprKind::Local(n) => {
                let (var, _) = env.get(n).ok_or_else(|| internal(&self.fn_name, format!("local `{n}` unbound")))?;
                FirExpr::Var(*var)
            }
            MirExprKind::Field { base, field } => {
                let base = self.fir_lower_expr(base, b, env)?;
                FirExpr::Field { base: Box::new(base), field: field.clone() }
            }
            MirExprKind::Unary { op, operand } => {
                let v = self.fir_lower_expr(operand, b, env)?;
                match op {
                    UnaryOp::Not if operand.ty == MirType::Bool => prim(FirPrim::Not, vec![v]),
                    UnaryOp::BitNot => prim(FirPrim::BitNot(int_width(self, &operand.ty)?), vec![v]),
                    UnaryOp::Neg if operand.ty == MirType::Decimal => self.fir_dec_neg(e, v, b)?,
                    UnaryOp::Neg => {
                        let w = int_width(self, &operand.ty)?;
                        let v = b.atom(self, v, FirType::Int(w), "$neg");
                        self.fir_check(b, site_addr(e), SiteKind::NegOverflow, 0, prim(FirPrim::NegOk(w), vec![v.clone()]))?;
                        prim(FirPrim::Neg(w), vec![v])
                    }
                    UnaryOp::Not => return Err(unsupported(&self.fn_name, "`not` on a non-`Bool` operand")),
                }
            }
            MirExprKind::Binary { op, lhs, rhs } => self.fir_binary(e, *op, lhs, rhs, b, env)?,
            MirExprKind::Cast(inner) => self.fir_cast(e, inner, b, env)?,
            MirExprKind::Call { callee, args } => self.fir_call(e, callee, args, b, env)?,
            MirExprKind::Runtime { symbol, args, .. } => self.fir_seq_runtime(e, symbol, args, b, env)?,
            MirExprKind::Record { name, fields } => {
                let fields = fields.iter().map(|(n, _)| n.clone()).zip(self.fir_parts(fields.iter().map(|(_, v)| v), b, env)?).collect();
                FirExpr::Ctor { ty: FirType::Record(name.clone()), variant: None, fields }
            }
            MirExprKind::Variant { choice, tag, fields } => {
                let name = self.spec.mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag)).map(|v| v.name.clone());
                let name = name.ok_or_else(|| internal(&self.fn_name, format!("unknown variant tag {tag} of `{choice}`")))?;
                let fields = fields.iter().map(|(n, _)| n.clone()).zip(self.fir_parts(fields.iter().map(|(_, v)| v), b, env)?).collect();
                FirExpr::Ctor { ty: FirType::Choice(choice.clone()), variant: Some((name, *tag)), fields }
            }
            MirExprKind::ArrayLit(items) => FirExpr::Array(self.fir_parts(items.iter(), b, env)?),
            MirExprKind::ArrayGet { array, index } => {
                let MirType::Array(_, len) = &array.ty else { return Err(internal(&self.fn_name, "array read of a non-array")) };
                let a = self.fir_lower_expr(array, b, env)?;
                let a = b.atom(self, a, self.ty(&array.ty)?, "$arr");
                let i = self.fir_lower_expr(index, b, env)?;
                let i = b.atom(self, i, self.ty(&index.ty)?, "$idx");
                self.fir_check(b, site_addr(e), SiteKind::ArrayBounds, 0, prim(FirPrim::IndexOk(*len), vec![i.clone()]))?;
                prim(FirPrim::ArrayGet, vec![a, i])
            }
            MirExprKind::Rotate { left, value, count } => {
                let w = int_width(self, &value.ty)?;
                let v = self.fir_lower_expr(value, b, env)?;
                let c = self.fir_lower_expr(count, b, env)?;
                let c = b.atom(self, c, self.ty(&count.ty)?, "$count");
                self.fir_check(b, site_addr(e), SiteKind::RotateCount, 0, prim(FirPrim::CountOk(w), vec![c.clone()]))?;
                prim(if *left { FirPrim::RotL(w) } else { FirPrim::RotR(w) }, vec![v, c])
            }
            MirExprKind::Wrapping { op, lhs, rhs } => {
                let w = int_width(self, &lhs.ty)?;
                let a = self.fir_lower_expr(lhs, b, env)?;
                let r = self.fir_lower_expr(rhs, b, env)?;
                prim(FirPrim::Wrap(*op, w), vec![a, r])
            }
            MirExprKind::BitCount(kind, value) => {
                let w = int_width(self, &value.ty)?;
                prim(FirPrim::BitCount(*kind, w), vec![self.fir_lower_expr(value, b, env)?])
            }
            MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => self.fir_own_expr(e, x, b, env)?,
            MirExprKind::View { op, args } => self.fir_view(e, *op, args, b, env)?,
        })
    }

    // @sace-calls fir_lower_expr
    // @sace-calls fir_fresh_operands
    /// Constructor fields / array elements in order; a later one may not update in place a local
    /// an earlier one read (`Pair(xs: xs, n: listPush(xs, 1))` would keep the stale `xs`).
    fn fir_parts<'m>(&mut self, items: impl Iterator<Item = &'m MirExpr> + Clone, b: &mut Builder, env: &mut Env) -> Result<Vec<FirExpr>, FirError> {
        self.fir_fresh_operands(&items.clone().map(|v| (Some(v), None::<&str>)).collect::<Vec<_>>())?;
        items.map(|v| self.fir_lower_expr(v, b, env)).collect()
    }

    // @sace-calls int_width
    // @sace-calls site_addr
    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls wrap
    // @sace-calls fir_dec_binary
    fn fir_binary(&mut self, e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        if lhs.ty == MirType::Decimal && !matches!(op, BinOp::And | BinOp::Or) { return self.fir_dec_binary(e, op, lhs, rhs, b, env); }
        if matches!(op, BinOp::And | BinOp::Or) {
            if lhs.ty != MirType::Bool || rhs.ty != MirType::Bool {
                return Err(unsupported(&self.fn_name, "`and` / `or` on non-`Bool` operands"));
            }
            let l = self.fir_lower_expr(lhs, b, env)?;
            let mut rb = Builder::default();
            self.cond_depth += 1;
            let r = self.fir_lower_expr(rhs, &mut rb, env);
            self.cond_depth -= 1;
            let r = rb.wrap(r?);
            let (t, f) = if op == BinOp::And { (r, FirExpr::Lit(FirLit::Bool(false))) } else { (FirExpr::Lit(FirLit::Bool(true)), r) };
            let ite = FirExpr::Ite { cond: Box::new(l), then_e: Box::new(t), else_e: Box::new(f) };
            return Ok(if fir_can_fault(&ite) { b.atom(self, ite, FirType::Bool, "$sc") } else { ite });
        }
        let w_opt = lhs.ty.int_width();
        let structural = matches!(op, BinOp::Eq | BinOp::Ne) && lhs.ty == rhs.ty
            && matches!(lhs.ty, MirType::Record(_) | MirType::Choice(_));
        if w_opt.is_none() && lhs.ty != MirType::Bool && !structural {
            return Err(unsupported(&self.fn_name, format!("binary `{op}` on {:?}", lhs.ty)));
        }
        let l = self.fir_lower_expr(lhs, b, env)?;
        let r = self.fir_lower_expr(rhs, b, env)?;
        let cmp = |c: FirCmp| Ok(prim(FirPrim::Cmp(c, w_opt), vec![l.clone(), r.clone()]));
        match op {
            BinOp::Eq => return cmp(FirCmp::Eq),
            BinOp::Ne => return cmp(FirCmp::Ne),
            BinOp::Lt => return cmp(FirCmp::Lt),
            BinOp::Le => return cmp(FirCmp::Le),
            BinOp::Gt => return cmp(FirCmp::Gt),
            BinOp::Ge => return cmp(FirCmp::Ge),
            _ => {}
        }
        let w = int_width(self, &lhs.ty)?;
        let addr = site_addr(e);
        let simple = |p: FirPrim| Ok(prim(p, vec![l.clone(), r.clone()]));
        match op {
            BinOp::BitAnd => return simple(FirPrim::BitAnd(w)),
            BinOp::BitOr => return simple(FirPrim::BitOr(w)),
            BinOp::BitXor => return simple(FirPrim::BitXor(w)),
            _ => {}
        }
        let l = b.atom(self, l, FirType::Int(w), "$lhs");
        let r = b.atom(self, r, self.ty(&rhs.ty)?, "$rhs");
        let lr = vec![l.clone(), r.clone()];
        let (checks, result): (Vec<(SiteKind, FirExpr)>, FirPrim) = match op {
            BinOp::Add => (vec![(SiteKind::AddOverflow, prim(FirPrim::AddOk(w), lr.clone()))], FirPrim::Add(w)),
            BinOp::Sub => (vec![(SiteKind::SubOverflow, prim(FirPrim::SubOk(w), lr.clone()))], FirPrim::Sub(w)),
            BinOp::Mul => (vec![(SiteKind::MulOverflow, prim(FirPrim::MulOk(w), lr.clone()))], FirPrim::Mul(w)),
            BinOp::Div | BinOp::Rem => {
                let (zero, ovf, p) = if op == BinOp::Div { (SiteKind::DivZero, SiteKind::DivOverflow, FirPrim::Div(w)) } else { (SiteKind::RemZero, SiteKind::RemOverflow, FirPrim::Rem(w)) };
                let mut checks = vec![(zero, prim(FirPrim::NonZero(w), vec![r.clone()]))];
                if w.is_signed() {
                    checks.push((ovf, prim(FirPrim::DivOk(w), lr.clone())));
                }
                (checks, p)
            }
            BinOp::Shl | BinOp::Shr => {
                let p = if op == BinOp::Shl { FirPrim::Shl(w) } else { FirPrim::Shr(w) };
                (vec![(SiteKind::ShiftCount, prim(FirPrim::CountOk(w), vec![r.clone()]))], p)
            }
            other => return Err(unsupported(&self.fn_name, format!("binary `{other}`"))),
        };
        for (kind, cond) in checks {
            self.fir_check(b, addr, kind, 0, cond)?;
        }
        Ok(prim(result, lr))
    }

    // @sace-calls site_addr
    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls fir_dec_cast
    fn fir_cast(&mut self, e: &MirExpr, inner: &MirExpr, b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        let v = self.fir_lower_expr(inner, b, env)?;
        if e.ty == MirType::Decimal && inner.ty != MirType::Decimal { return self.fir_dec_cast(inner, v); }
        let (MirType::Int(from), MirType::Int(to)) = (&inner.ty, &e.ty) else {
            if inner.ty == e.ty {
                return Ok(v);
            }
            return Err(unsupported(&self.fn_name, format!("a cast from {:?} to {:?}", inner.ty, e.ty)));
        };
        if from == to {
            return Ok(v);
        }
        let (from, to) = (*from, *to);
        if !cast_can_fault(&inner.ty, &e.ty) {
            return Ok(prim(FirPrim::Cast { from, to }, vec![v]));
        }
        let v = b.atom(self, v, FirType::Int(from), "$cast");
        self.fir_check(b, site_addr(e), SiteKind::CastOverflow, 0, prim(FirPrim::CastOk { from, to }, vec![v.clone()]))?;
        Ok(prim(FirPrim::Cast { from, to }, vec![v]))
    }

    // @sace-calls internal
    // @sace-calls site_addr
    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_read_place
    // @sace-calls fir_assign_place
    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls fresh
    // @sace-calls push_let
    // @sace-calls fir_seq_call
    // @sace-calls fir_pure
    /// A pure user call: arguments, each callee `requires` clause check, the call, then the
    /// write-back of `edit` arguments.
    fn fir_call(&mut self, e: &MirExpr, callee: &str, args: &[MirArg], b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        let Some(f) = self.spec.mir.function(callee) else {
            return Err(unsupported(&self.fn_name, format!("a call to `extern` / unknown `{callee}`")));
        };
        if let Some(v) = self.fir_seq_call(callee, args, b, env)? { return Ok(v); }
        if !self.spec.fir_pure(f) {
            return Err(unsupported(&self.fn_name, format!("a call to effectful `{callee}`")));
        }
        let mut vals = Vec::new();
        let mut places = Vec::new();
        for (arg, param) in args.iter().zip(&f.params) {
            let v = match arg {
                MirArg::Value(v) => self.fir_lower_expr(v, b, env)?,
                MirArg::Place(p) => {
                    places.push(p);
                    self.fir_read_place(p, env)?
                }
            };
            vals.push(b.atom(self, v, self.ty(&param.ty)?, &param.name));
        }
        for clause in 0..self.spec.requires_count(callee) {
            let pre = FirExpr::Requires { callee: callee.to_string(), clause, args: vals.clone() };
            self.fir_check(b, site_addr(e), SiteKind::Requires, clause, pre)?;
        }
        let call = FirExpr::Call { callee: callee.to_string(), args: vals };
        let ret = self.ty(&f.ret)?;
        let edits: Vec<&crate::mir::MirParam> = f.params.iter().filter(|p| p.mode == ParamMode::Edit).collect();
        if edits.is_empty() {
            return Ok(b.atom(self, call, ret, "$call"));
        }
        if self.cond_depth > 0 { return Err(unsupported(&self.fn_name, "an `edit` call inside a short-circuit operand")); }
        if edits.len() != places.len() { return Err(internal(&self.fn_name, format!("`{callee}` takes {} edit argument(s), got {}", edits.len(), places.len()))); }
        let r = self.fresh(ret, "$call");
        let mut binds = vec![r.clone()];
        for p in &edits {
            binds.push(self.fresh(self.ty(&p.ty)?, &p.name));
        }
        let outs: Vec<FirExpr> = binds[1..].iter().map(|bd| FirExpr::Var(bd.var)).collect();
        b.push_let(binds, call);
        for (place, out) in places.into_iter().zip(outs) {
            let whole = MirPlace { local: place.local.clone(), fields: place.fields.clone(), ty: place.ty.clone() };
            self.fir_assign_place(&whole, out, b, env)?;
        }
        Ok(FirExpr::Var(r.var))
    }

    // @sace-calls site_addr
    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_check
    // @sace-calls atom
    fn fir_view(&mut self, e: &MirExpr, op: ViewOp, args: &[MirExpr], b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        let mut vals = Vec::new();
        for a in args {
            let v = self.fir_lower_expr(a, b, env)?;
            vals.push(b.atom(self, v, self.ty(&a.ty)?, "$view"));
        }
        let (check, p) = match op {
            ViewOp::AsSlice if matches!(args.first().map(|a| &a.ty), Some(MirType::Array(..))) => (None, FirPrim::AsSlice),
            ViewOp::SliceLength => (None, FirPrim::SliceLen),
            ViewOp::SliceGet => (Some(FirPrim::SliceIndexOk), FirPrim::SliceGet),
            ViewOp::SubSlice => (Some(FirPrim::SubSliceOk), FirPrim::SubSlice),
            other => return Err(unsupported(&self.fn_name, format!("view operation {other:?}"))),
        };
        if let Some(ok) = check {
            self.fir_check(b, site_addr(e), SiteKind::SliceBounds, 0, prim(ok, vals.clone()))?;
        }
        Ok(prim(p, vals))
    }
}

/// `base` with the value at field path `fields` replaced by `value`.
fn fir_with_path(base: FirExpr, fields: &[String], value: FirExpr) -> FirExpr {
    match fields.split_first() {
        None => value,
        Some((field, rest)) => {
            let inner = FirExpr::Field { base: Box::new(base.clone()), field: field.clone() };
            FirExpr::With { base: Box::new(base), field: field.clone(), value: Box::new(fir_with_path(inner, rest, value)) }
        }
    }
}

/// `true` if evaluating `e` can fault (it contains a check or a call).
pub(super) fn fir_can_fault(e: &FirExpr) -> bool {
    match e {
        FirExpr::Check { .. } | FirExpr::Call { .. } | FirExpr::Requires { .. } => true,
        FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => false,
        FirExpr::Let { value, body, .. } => fir_can_fault(value) || fir_can_fault(body),
        FirExpr::Ite { cond, then_e, else_e } => fir_can_fault(cond) || fir_can_fault(then_e) || fir_can_fault(else_e),
        FirExpr::Match { scrutinee, arms } => fir_can_fault(scrutinee) || arms.iter().any(|a| fir_can_fault(&a.body)),
        FirExpr::Ctor { fields, .. } => fields.iter().any(|(_, v)| fir_can_fault(v)),
        FirExpr::Field { base, .. } | FirExpr::Ret(base) => fir_can_fault(base),
        FirExpr::With { base, value, .. } => fir_can_fault(base) || fir_can_fault(value),
        FirExpr::Tuple(xs) | FirExpr::Array(xs) | FirExpr::Prim { args: xs, .. } => xs.iter().any(fir_can_fault),
        FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } => true,
        FirExpr::ForRange { start, end, init, body, invariants, .. } => {
            !invariants.is_empty() ||
            fir_can_fault(start) || fir_can_fault(end) || init.iter().any(fir_can_fault) || fir_can_fault(body)
        }
    }
}
