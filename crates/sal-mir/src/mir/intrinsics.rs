//! Phase 1.1.1 intrinsics in `SAL-MIR`: fixed-size array literals and `arrayGet` /
//! `arraySet` / `arrayLength`, bitwise operators with checked shift counts, `rotateLeft` /
//! `rotateRight`, and `assert` / `assertEq` (both trap with `TRAP_ASSERT`).
//!
//! Every operand is evaluated exactly once, left to right: `assertEq` binds both sides to
//! temporaries before its structural `!=` test, `arraySet` evaluates index then value before
//! the backend's bounds check, and `arrayGet` snapshots its array before an effectful index.

use super::branch::truth;
use super::lower::{FnLower, not};
use super::stmt::lowered_ends;
use super::{MirArm, MirBinding, MirError, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType, TRAP_ASSERT};
use sal_core::ast::{BinOp, CallArg, Expr, UnaryOp};
use sal_core::builtins::lookup_builtin;
use sal_core::numeric::IntWidth;

const INT64: MirType = MirType::Int(IntWidth::Int64);

fn unit() -> MirExpr {
    MirExpr::new(MirType::Unit, MirExprKind::Zero)
}

/// `true` for the `Int64` / `Int32` / `UInt32` array index types.
pub(super) fn is_index_type(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(IntWidth::Int64 | IntWidth::Int32 | IntWidth::UInt32))
}

/// Shift / rotate count type: the value's own type or `UInt32`.
pub(super) fn count_ok(value: &MirType, count: &MirType) -> bool {
    matches!(value, MirType::Int(_)) && (count == value || *count == MirType::Int(IntWidth::UInt32))
}

fn binary(op: BinOp, ty: MirType, lhs: MirExpr, rhs: MirExpr) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

fn bool_lit(b: bool) -> MirExpr {
    MirExpr::new(MirType::Bool, MirExprKind::Bool(b))
}

/// `true` for `x`, `x.a`, `x.a.b`: reading it can neither trap nor have side effects.
fn is_local_path(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) => true,
        MirExprKind::Field { base, .. } => is_local_path(base),
        _ => false,
    }
}

/// `true` if evaluating `e` can never call, branch, or mutate (literals, names, operators).
pub(super) fn trivially_pure(e: &Expr) -> bool {
    match e {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => true,
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } => trivially_pure(expr),
        Expr::FieldAccess { base, .. } => trivially_pure(base),
        Expr::Binary { lhs, rhs, .. } => trivially_pure(lhs) && trivially_pure(rhs),
        Expr::ArrayLit { elements, .. } => elements.iter().all(trivially_pure),
        Expr::Call { .. }
        | Expr::MethodCall { .. }
        | Expr::Try { .. }
        | Expr::If { .. }
        | Expr::IfLet { .. }
        | Expr::Match { .. }
        | Expr::Closure { .. }
        | Expr::Unsafe { .. }
        | Expr::CallExpr { .. } => false,
    }
}

/// `x || y || ...` (`false` when empty).
fn any(parts: Vec<MirExpr>) -> MirExpr {
    parts.into_iter().reduce(|x, y| binary(BinOp::Or, MirType::Bool, x, y)).unwrap_or_else(|| bool_lit(false))
}

fn flag_place(local: &str) -> MirPlace {
    MirPlace { local: local.to_string(), fields: Vec::new(), ty: MirType::Bool }
}

impl FnLower<'_, '_> {
    // @sace-calls unit
    // @sace-calls spill_at
    // @sace-calls count_ok
    // @sace-calls not
    // @sace-calls is_local_path
    // @sace-calls trivially_pure
    // @sace-calls spill_value
    /// Lower an intrinsic call (`hint` types an untyped `rotateLeft` / `rotateRight` value);
    /// `Ok(None)` if `callee` is not an intrinsic.
    // @sace-calls lower_index
    // @sace-calls lower_assert_eq
    // @sace-calls read_value
    // @sace-calls owned_value
    // @sace-calls set_owned_elem
    // @sace-calls lower_array_get
    // @sace-calls target_qual
    // @sace-calls displaced_drop
    pub(super) fn lower_intrinsic(&mut self, callee: &str, args: &[CallArg], hint: Option<&MirType>) -> Result<Option<MirExpr>, MirError> {
        let value = match (callee, args) {
            ("arrayLength", [a]) => {
                let arr = self.lower_expr(&a.expr, None)?;
                // A fresh owning array (`arrayLength([own(1), own(2)])`) is parked and dropped.
                let arr = self.read_value(arr);
                let MirType::Array(_, len) = arr.ty else { return self.err(format!("`arrayLength` expects an Array, got {:?}", arr.ty)) };
                // Only a plain local path is free to skip: calls, reads and traps must still run.
                if !is_local_path(&arr) {
                    self.pre.push(MirStmt::Expr(arr));
                }
                MirExpr::new(INT64, MirExprKind::Int(i128::try_from(len).unwrap_or(i128::MAX)))
            }
            // MVS: an effectful index (e.g. `mutate(edit arr)`) must not change the array value
            // already read; see `array_get` for when the snapshot is provably unobservable.
            ("arrayGet", [a, i]) => self.lower_array_get(a, i)?,
            ("arraySet" | "sliceSet", [a, i, v]) => {
                // @sace-calls array_destination
                let (place, stores) = self.array_destination(&a.expr)?;
                let (MirType::Array(elem, _) | MirType::Slice(elem)) = place.ty.clone() else { return self.err(format!("`arraySet` expects an Array place, got {:?}", place.ty)) };
                let index = self.lower_index(&i.expr)?;
                let mark = self.pre.len();
                let value = self.lower_expr(&v.expr, Some(&elem))?;
                let value = self.owned_value(value);
                if value.ty != *elem {
                    return self.err(format!("`arraySet` value expects {elem:?}, got {:?}", value.ty));
                }
                let index = self.spill_at(mark, index);
                let elem_qual = self.target_qual(&place).project_elem(0);
                if self.displaced_drop(&elem, &elem_qual) {
                    if matches!(place.ty, MirType::Slice(_)) {
                        return self.err("sliceSet of owning or secret-buffer elements is unsupported");
                    }
                    self.set_owned_elem(place, index, value, elem_qual)?;
                } else {
                    self.pre.push(MirStmt::ArraySet { place, index, value });
                }
                self.pre.extend(stores.into_iter().rev());
                unit()
            }
            ("rotateLeft" | "rotateRight", [v, c]) => {
                let value = self.lower_expr(&v.expr, hint.filter(|t| matches!(t, MirType::Int(_))))?;
                let mark = self.pre.len();
                let count = self.lower_expr(&c.expr, Some(&value.ty))?;
                let value = self.spill_at(mark, value);
                if !count_ok(&value.ty, &count.ty) {
                    return self.err(format!("`{callee}` expects an integer value and matching/UInt32 count, got {:?} and {:?}", value.ty, count.ty));
                }
                let ty = value.ty.clone();
                MirExpr::new(ty, MirExprKind::Rotate { left: callee == "rotateLeft", value: Box::new(value), count: Box::new(count) })
            }
            ("wrappingAdd" | "wrappingSub" | "wrappingMul", [a, b]) => {
                let h = hint.filter(|t| matches!(t, MirType::Int(_)));
                let swap = h.is_none() && a.expr.is_untyped_numeric() && !b.expr.is_untyped_numeric();
                let (first, second) = if swap { (&b.expr, &a.expr) } else { (&a.expr, &b.expr) };
                let x = self.lower_expr(first, h)?;
                let mark = self.pre.len();
                let y = self.lower_expr(second, Some(&x.ty))?;
                let x = self.spill_at(mark, x);
                let (lhs, rhs) = if swap { (y, x) } else { (x, y) };
                if !matches!(lhs.ty, MirType::Int(_)) || lhs.ty != rhs.ty {
                    return self.err(format!("`{callee}` expects matching integer operands, got {:?} and {:?}", lhs.ty, rhs.ty));
                }
                let ty = lhs.ty.clone();
                let op = match callee {
                    "wrappingAdd" => crate::mir::WrapOp::Add,
                    "wrappingSub" => crate::mir::WrapOp::Sub,
                    _ => crate::mir::WrapOp::Mul,
                };
                MirExpr::new(ty, MirExprKind::Wrapping { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
            }
            ("popCount" | "leadingZeros" | "trailingZeros", [v]) => {
                let value = self.lower_expr(&v.expr, None)?;
                if !matches!(value.ty, MirType::Int(_)) {
                    return self.err(format!("`{callee}` expects an integer value, got {:?}", value.ty));
                }
                let kind = match callee {
                    "leadingZeros" => crate::mir::BitCount::Leading,
                    "trailingZeros" => crate::mir::BitCount::Trailing,
                    _ => crate::mir::BitCount::Ones,
                };
                MirExpr::new(INT64, MirExprKind::BitCount(kind, Box::new(value)))
            }
            ("assert", [c]) => {
                let cond = self.lower_expr(&c.expr, Some(&MirType::Bool))?;
                if cond.ty != MirType::Bool {
                    return self.err(format!("`assert` expects Bool, got {:?}", cond.ty));
                }
                self.pre.push(MirStmt::TrapIf { cond: not(cond), code: TRAP_ASSERT });
                unit()
            }
            ("assertEq", [l, r]) => self.lower_assert_eq(&l.expr, &r.expr)?,
            _ => return Ok(None),
        };
        Ok(Some(value))
    }

    /// The current value of `place` (`x`, `x.a.b`) as a read of `Local` folded through `Field`s.
    fn place_value(&self, place: &MirPlace) -> Result<MirExpr, MirError> {
        let root = self.scopes.iter().rev().find_map(|s| s.values().find(|(l, _)| *l == place.local)).map(|(_, t)| t.clone());
        let Some(mut ty) = root else { return self.err(format!("unknown `arraySet` place `{}`", place.local)) };
        let mut e = MirExpr::new(ty.clone(), MirExprKind::Local(place.local.clone()));
        for field in &place.fields {
            let Some(f) = self.m.tys.record_field(&ty, field) else { return self.err(format!("place has no field `.{field}`")) };
            ty = f.ty.clone();
            e = MirExpr::new(ty.clone(), MirExprKind::Field { base: Box::new(e), field: field.clone() });
        }
        Ok(e)
    }

    // @sace-calls spill_value
    // @sace-calls place_value
    // @sace-calls secret_bind
    /// `arraySet` of an element holding `Own` boxes or runtime-held secret buffers (qualified
    /// `qual`): index, then value (both bound), then the old element is copied out (the bounds
    /// check) into a `$old` slot qualified `qual`, replaced, and dropped (scrubbed, then freed).
    fn set_owned_elem(&mut self, place: MirPlace, index: MirExpr, value: MirExpr, qual: super::secret_scrub::SecretQual) -> Result<(), MirError> {
        let (index, value) = (self.spill_value(index), self.spill_value(value));
        let array = if place.fields.is_empty() { MirExpr::new(place.ty.clone(), MirExprKind::Local(place.local.clone())) } else { self.place_value(&place)? };
        let old = self.fresh("$old");
        self.secret_bind(&old, qual);
        let get = MirExpr::new(value.ty.clone(), MirExprKind::ArrayGet { array: Box::new(array), index: Box::new(index.clone()) });
        let slot = MirPlace { local: old.clone(), fields: Vec::new(), ty: value.ty.clone() };
        self.pre.push(MirStmt::Let { name: old, ty: value.ty.clone(), value: get });
        self.pre.push(MirStmt::ArraySet { place, index, value });
        self.pre.push(MirStmt::Drop(slot));
        Ok(())
    }

    // @sace-calls is_index_type
    /// Array index typed like the checker: an untyped literal is `Int`.
    pub(super) fn lower_index(&mut self, e: &Expr) -> Result<MirExpr, MirError> {
        let index = self.lower_expr(e, Some(&INT64))?;
        if !is_index_type(&index.ty) {
            return self.err(format!("array index expects Int, Int32 or UInt32, got {:?}", index.ty));
        }
        Ok(index)
    }

    // @sace-calls fresh
    // @sace-calls owning
    /// `[value; count]`: `value` is lowered once and, unless it is already a literal or a
    /// local, bound to a `$rep` temporary that every slot copies (the checker only admits
    /// plain-data element types, so the copies never alias owned storage).
    pub(super) fn lower_array_repeat(&mut self, value: &Expr, count: usize, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let want = match hint {
            Some(MirType::Array(elem, _)) => Some((**elem).clone()),
            _ => None,
        };
        let v = self.lower_expr(value, want.as_ref())?;
        if want.as_ref().is_some_and(|w| *w != v.ty) || self.owning(&v.ty) {
            return self.err(format!("`[value; count]` cannot repeat a value of type {:?}", v.ty));
        }
        let atom = matches!(
            v.kind,
            MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero | MirExprKind::Local(_)
        );
        let v = if atom || lowered_ends(&self.pre) {
            v
        } else {
            let name = self.fresh("$rep");
            let ty = v.ty.clone();
            self.pre.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value: v });
            MirExpr::new(ty, MirExprKind::Local(name))
        };
        Ok(MirExpr::new(MirType::Array(Box::new(v.ty.clone()), count), MirExprKind::ArrayLit(vec![v; count])))
    }

    // @sace-calls spill_exprs
    // @sace-calls owned_value
    // @sace-calls hold_sibling
    // @sace-calls adopt_siblings
    /// `[e0, e1, ...]` typed by the expected `Array<T, N>` or else by its first element; owning
    /// elements are held in `$sib` slots until the literal is built (see `hold_sibling`).
    pub(super) fn lower_array_lit(&mut self, elements: &[Expr], hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let mut elem = match hint {
            Some(MirType::Array(elem, _)) => Some((**elem).clone()),
            _ => None,
        };
        let mut values: Vec<MirExpr> = Vec::with_capacity(elements.len());
        let mut held = Vec::new();
        for (idx, e) in elements.iter().enumerate() {
            let mark = self.pre.len();
            let v = self.lower_expr(e, elem.as_ref())?;
            let v = self.owned_value(v);
            self.spill_exprs(mark, values.iter_mut());
            let v = if idx + 1 < elements.len() { self.hold_sibling(v, &mut held) } else { v };
            match &elem {
                Some(want) if *want != v.ty => return self.err(format!("array literal element {:?} mismatches {want:?}", v.ty)),
                Some(_) => {}
                None => elem = Some(v.ty.clone()),
            }
            values.push(v);
        }
        self.adopt_siblings(&held);
        let Some(elem) = elem else { return self.err("array literal needs at least one element") };
        Ok(MirExpr::new(MirType::Array(Box::new(elem), values.len()), MirExprKind::ArrayLit(values)))
    }

    // @sace-calls count_ok
    // @sace-calls binary
    /// Bitwise `&` `|` `^` `<<` `>>` result (the left operand's integer type).
    pub(super) fn bitwise_binary(&self, op: BinOp, l: MirExpr, r: MirExpr) -> Result<MirExpr, MirError> {
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let ok = if shift { count_ok(&l.ty, &r.ty) } else { matches!(l.ty, MirType::Int(_)) && l.ty == r.ty };
        if !ok {
            return self.err(format!("bitwise `{op}` requires integer operands, got {:?} and {:?}", l.ty, r.ty));
        }
        Ok(binary(op, l.ty.clone(), l, r))
    }

    /// `~x` on an integer.
    pub(super) fn lower_bit_not(&mut self, operand: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let v = self.lower_expr(operand, hint.filter(|t| matches!(t, MirType::Int(_))))?;
        if !matches!(v.ty, MirType::Int(_)) {
            return self.err(format!("`~` requires an integer operand, got {:?}", v.ty));
        }
        Ok(MirExpr::new(v.ty.clone(), MirExprKind::Unary { op: UnaryOp::BitNot, operand: Box::new(v) }))
    }

    // @sace-calls spill_at
    // @sace-calls spill_value
    // @sace-calls unit
    // @sace-calls not_equal
    /// `assertEq(a, b)`: both sides once, left to right, then `TrapIf(a != b)`.
    fn lower_assert_eq(&mut self, lhs: &Expr, rhs: &Expr) -> Result<MirExpr, MirError> {
        let swap = lhs.is_untyped_numeric() && !rhs.is_untyped_numeric();
        let (first, second) = if swap { (rhs, lhs) } else { (lhs, rhs) };
        let x = self.lower_expr(first, None)?;
        if lowered_ends(&self.pre) {
            return Ok(unit());
        }
        let mark = self.pre.len();
        let y = self.lower_expr(second, Some(&x.ty))?;
        if lowered_ends(&self.pre) {
            return Ok(unit());
        }
        let x = self.spill_at(mark, x);
        let (a, b) = if swap { (y, x) } else { (x, y) };
        if a.ty != b.ty {
            return self.err(format!("`assertEq` operands differ: {:?} vs {:?}", a.ty, b.ty));
        }
        let (a, b) = (self.spill_value(a), self.spill_value(b));
        let cond = self.not_equal(&a, &b)?;
        self.pre.push(MirStmt::TrapIf { cond, code: TRAP_ASSERT });
        Ok(unit())
    }

    // @sace-calls binary
    // @sace-calls truth
    // @sace-calls not
    // @sace-calls any
    // @sace-calls choice_not_equal
    // @sace-calls bytes_not_equal
    /// Structural `a != b` over scalars, strings, bytes, records, arrays and choices (operands
    /// are stable); loops and payload matches it needs are pushed onto the preamble.
    fn not_equal(&mut self, a: &MirExpr, b: &MirExpr) -> Result<MirExpr, MirError> {
        match &a.ty {
            MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Decimal | MirType::Bool | MirType::Handle => {
                Ok(binary(BinOp::Ne, MirType::Bool, a.clone(), b.clone()))
            }
            // A pool `Id<T>` is one generation-tagged word: equal ids are equal words.
            MirType::Container(family, _) if family == "Id" => Ok(binary(BinOp::Ne, MirType::Bool, a.clone(), b.clone())),
            MirType::Unit => Ok(bool_lit(false)),
            MirType::String => {
                let eq = self.runtime("stringEquals", vec![a.clone(), b.clone()], MirType::Bool)?;
                Ok(not(truth(eq)))
            }
            MirType::Bytes => self.bytes_not_equal(a, b),
            MirType::Choice(name) => self.choice_not_equal(name, a, b),
            MirType::Record(name) => {
                let fields = self.m.tys.records.get(name).map(|r| r.fields.clone()).unwrap_or_default();
                let field = |base: &MirExpr, f: &super::MirField| {
                    MirExpr::new(f.ty.clone(), MirExprKind::Field { base: Box::new(base.clone()), field: f.name.clone() })
                };
                let mut parts = Vec::with_capacity(fields.len());
                for f in &fields {
                    parts.push(self.not_equal(&field(a, f), &field(b, f))?);
                }
                Ok(any(parts))
            }
            MirType::Array(elem, len) => {
                let get = |arr: &MirExpr, i: usize| {
                    let index = MirExpr::new(INT64, MirExprKind::Int(i128::try_from(i).unwrap_or(i128::MAX)));
                    MirExpr::new((**elem).clone(), MirExprKind::ArrayGet { array: Box::new(arr.clone()), index: Box::new(index) })
                };
                let mut parts = Vec::with_capacity(*len);
                for i in 0..*len {
                    parts.push(self.not_equal(&get(a, i), &get(b, i))?);
                }
                Ok(any(parts))
            }
            other => self.err(format!("`assertEq` is unsupported on {other:?} in SAL-MIR")),
        }
    }

    /// `sal_rt_*` call of the builtin `name` returning `ty`.
    fn runtime(&self, name: &str, args: Vec<MirExpr>, ty: MirType) -> Result<MirExpr, MirError> {
        let Some(spec) = lookup_builtin(name) else { return self.err(format!("missing `{name}` runtime builtin")) };
        let check_error = name == "bytesGet";
        Ok(MirExpr::new(ty, MirExprKind::Runtime { symbol: spec.rt_symbol.to_string(), args, check_error }))
    }

    // @sace-calls runtime
    // @sace-calls flag_place
    /// `let $ne = len(a) != len(b); if not $ne { for $bi in 0..len(a) { if a[$bi] != b[$bi]
    /// { $ne = true; break } } }`.
    fn bytes_not_equal(&mut self, a: &MirExpr, b: &MirExpr) -> Result<MirExpr, MirError> {
        let len = |this: &Self, x: &MirExpr| this.runtime("bytesLength", vec![x.clone()], INT64);
        let (la, lb) = (len(self, a)?, len(self, b)?);
        let (flag, var) = (self.fresh("$ne"), self.fresh("$bi"));
        let i = MirExpr::new(INT64, MirExprKind::Local(var.clone()));
        let byte = |this: &Self, x: &MirExpr| this.runtime("bytesGet", vec![x.clone(), i.clone()], MirType::Int(IntWidth::UInt8));
        let differs = binary(BinOp::Ne, MirType::Bool, byte(self, a)?, byte(self, b)?);
        let hit = vec![MirStmt::Assign { place: flag_place(&flag), value: bool_lit(true) }, MirStmt::Break];
        let body = vec![MirStmt::If { cond: differs, then_body: hit, else_body: Vec::new() }];
        let scan = MirStmt::ForRange { var, ty: INT64, start: MirExpr::new(INT64, MirExprKind::Int(0)), end: la.clone(), body };
        let value = MirExpr::new(MirType::Bool, MirExprKind::Local(flag.clone()));
        self.pre.push(MirStmt::Let { name: flag, ty: MirType::Bool, value: binary(BinOp::Ne, MirType::Bool, la, lb) });
        self.pre.push(MirStmt::If { cond: not(value.clone()), then_body: vec![scan], else_body: Vec::new() });
        Ok(value)
    }

    // @sace-calls not_equal
    // @sace-calls any
    // @sace-calls flag_place
    /// `let $ne = true; match a { V(a..) => match b { V(b..) => $ne = <payload !=>, _ => {} } ... }`
    /// (tags first, then every payload field, recursively).
    fn choice_not_equal(&mut self, name: &str, a: &MirExpr, b: &MirExpr) -> Result<MirExpr, MirError> {
        let variants = self.m.tys.choices.get(name).map(|c| c.variants.clone()).unwrap_or_default();
        let flag = self.fresh("$ne");
        let mut arms = Vec::with_capacity(variants.len());
        for v in &variants {
            let side = |this: &mut Self| -> (Vec<MirBinding>, Vec<MirExpr>) {
                v.fields.iter().map(|f| {
                    let local = this.fresh("$cf");
                    let value = MirExpr::new(f.ty.clone(), MirExprKind::Local(local.clone()));
                    (MirBinding { local, field: f.name.clone(), ty: f.ty.clone() }, value)
                }).unzip()
            };
            let ((a_binds, a_vals), (b_binds, b_vals)) = (side(self), side(self));
            let outer = std::mem::take(&mut self.pre);
            let parts: Result<Vec<MirExpr>, MirError> = a_vals.iter().zip(&b_vals).map(|(x, y)| self.not_equal(x, y)).collect();
            let mut same_tag = std::mem::replace(&mut self.pre, outer);
            same_tag.push(MirStmt::Assign { place: flag_place(&flag), value: any(parts?) });
            let pattern = |bindings| MirPattern::Variant { name: v.name.clone(), tag: v.tag, bindings };
            let inner = vec![MirArm { pattern: pattern(b_binds), body: same_tag }, MirArm { pattern: MirPattern::Wildcard, body: Vec::new() }];
            arms.push(MirArm { pattern: pattern(a_binds), body: vec![MirStmt::Match { scrutinee: b.clone(), arms: inner }] });
        }
        self.pre.push(MirStmt::Let { name: flag.clone(), ty: MirType::Bool, value: bool_lit(true) });
        self.pre.push(MirStmt::Match { scrutinee: a.clone(), arms });
        Ok(MirExpr::new(MirType::Bool, MirExprKind::Local(flag)))
    }
}
