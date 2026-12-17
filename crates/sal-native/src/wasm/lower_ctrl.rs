//! `SAL-MIR` statements in WebAssembly 1.0 structured control flow: `let` / assignment,
//! `If`, `While`, half-open `ForRange` with `Break` / `Continue` (branch depths derived from
//! [`CodeBuf::depth`](super::encode::CodeBuf::depth)), scalar and `Choice` `Match`, `TrapIf`
//! (`unreachable` after releasing frame decimals and restoring the shadow stack), and returns.

use super::checked::emit_trap_exit;
use super::decimal::emit_dec_frame_release;
use super::encode::ValType;
use super::layout::{RetShape, is_mem, type_name, wasm_supports};
use super::lower::{Binding, MemLoc, WasmEmitter};
use super::numeric::{WasmScalar, emit_zero_val, scalar_of, wasm_val_type};
use super::WasmError;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType};

/// Where an assignable `SAL-MIR` place lives.
pub(super) enum PlaceRef {
    Local { idx: u32, scalar: WasmScalar },
    Mem { ty: MirType, loc: MemLoc },
}

impl WasmEmitter<'_> {
    // @sace-calls emit_stmt
    
pub fn emit_block(&mut self, stmts: &[MirStmt]) -> Result<(), WasmError> {
        for stmt in stmts {
            self.emit_stmt(stmt)?;
        }
        Ok(())
    }
    // @sace-calls emit_let
    // @sace-calls emit_assign
    // @sace-calls emit_if
    // @sace-calls emit_while
    // @sace-calls emit_for_range
    // @sace-calls emit_loop_exit
    // @sace-calls emit_array_set
    // @sace-calls emit_match
    // @sace-calls emit_trap_if
    // @sace-calls emit_return
    // @sace-calls emit_expr_stmt
    // @sace-calls heap_fail
    // @sace-calls wasm_scrub
    // @sace-calls heap_mark_secrets
    // @sace-calls wasm_proved_stmt
    fn emit_stmt(&mut self, stmt: &MirStmt) -> Result<(), WasmError> {
        match stmt {
            MirStmt::Let { name, ty, value } => self.emit_let(name, ty, value).and_then(|()| self.heap_mark_secrets(&MirPlace { local: name.clone(), fields: Vec::new(), ty: ty.clone() })),
            MirStmt::Assign { place, value } => self.emit_assign(place, value).and_then(|()| self.heap_mark_secrets(place)),
            MirStmt::If { cond, then_body, else_body } => self.emit_if(cond, then_body, else_body),
            MirStmt::While { cond, body } => self.emit_while(cond, body),
            MirStmt::ForRange { var, ty, start, end, body } => self.emit_for_range(var, ty, start, end, body),
            MirStmt::Break => self.emit_loop_exit(true),
            MirStmt::Continue => self.emit_loop_exit(false),
            MirStmt::ArraySet { place, index, value } => {
                let kind = if matches!(place.ty, MirType::Slice(_)) { sal_mir::fir::SiteKind::SliceBounds } else { sal_mir::fir::SiteKind::ArrayBounds };
                self.emit_array_set(place, index, value, self.wasm_proved_stmt(stmt, kind))
            }
            MirStmt::Match { scrutinee, arms } => self.emit_match(scrutinee, arms),
            MirStmt::TrapIf { code: sal_mir::mir::TRAP_CONTRACT, .. } if self.wasm_proved_stmt(stmt, sal_mir::fir::SiteKind::Contract) => Ok(()),
            MirStmt::TrapIf { cond, .. } => self.emit_trap_if(cond),
            MirStmt::Return(value) => self.emit_return(value.as_ref()),
            MirStmt::Expr(e) => self.emit_expr_stmt(e),
            MirStmt::Drop(place) if self.mir.needs_drop(&place.ty) => self.wasm_drop_own(place),
            MirStmt::Drop(place) => self.wasm_scrub(place),
        }
    }

    // @sace-calls reject_heap_value
    // @sace-calls store_value
    // @sace-calls emit_scalar
        // @sace-calls reject_heap_value
    // @sace-calls store_value
    // @sace-calls emit_scalar
    fn emit_let(&mut self, name: &str, ty: &MirType, value: &MirExpr) -> Result<(), WasmError> {
        if !wasm_supports(self.mir, ty) {
            self.reject_heap_value(value)?;
            return self.fail(format!("unsupported local binding type `{}` for `{name}` in WebAssembly 1.0", type_name(ty)));
        }
        if is_mem(ty) {
            if !self.mutated_locals.contains(name)
                && let MirExprKind::ArrayLit(elems) = &value.kind
                && let Some(addr) = self.ctx.rodata.lookup(elems, &value.ty)
            {
                self.locals.insert(name.to_string(), Binding::Mem { ty: ty.clone(), loc: MemLoc::Static(addr) });
                return Ok(());
            }
            let loc = self.temp_slot(ty)?;
            self.store_value(ty, value, &loc)?;
            self.locals.insert(name.to_string(), Binding::Mem { ty: ty.clone(), loc });
            return Ok(());
        }
        let scalar = self.emit_scalar(value)?;
        let idx = self.fresh_local(wasm_val_type(scalar));
        self.code.local_set(idx);
        self.locals.insert(name.to_string(), Binding::Scalar { idx, scalar });
        Ok(())
    }

        /// Storage of `place` (`x`, `x.a.b`); fails closed if `place` ever resolves to static `rodata`.
    pub fn place_ref(&self, place: &MirPlace) -> Result<PlaceRef, WasmError> {
        let (mut ty, mut loc) = match self.locals.get(&place.local) {
            Some(Binding::Scalar { idx, scalar }) if place.fields.is_empty() => {
                return Ok(PlaceRef::Local { idx: *idx, scalar: *scalar });
            }
            Some(Binding::EditScalar { addr_local, .. }) if place.fields.is_empty() => {
                return Ok(PlaceRef::Mem { ty: place.ty.clone(), loc: MemLoc::PtrLocal { idx: *addr_local, offset: 0 } });
            }
            Some(Binding::Mem { loc: MemLoc::Static(_), .. }) => {
                return self.fail(format!("internal error: cannot mutate static rodata binding `{}`", place.local));
            }
            Some(Binding::Mem { ty, loc }) => (ty.clone(), loc.clone()),
            _ => return self.fail(format!("`{}` is not an assignable place", place.local)),
        };
        for field in &place.fields {
            let Some(f) = self.mir.record_field(&ty, field) else {
                return self.fail(format!("place has no field `.{field}`"));
            };
            loc = loc.add_offset(f.offset);
            ty = f.ty.clone();
        }
        Ok(PlaceRef::Mem { ty, loc })
    }

    // @sace-calls place_ref
    // @sace-calls agg_into
    // @sace-calls place_value_qual
    // @sace-calls zeroing_scrub
    /// An aggregate assignment stages its value in a frame slot; a secret one starts from a
    /// zeroed slot (a short variant never carries stale bytes into the place) and zeroes the
    /// slot once copied (V2 App 3 B2).
    fn emit_assign(&mut self, place: &MirPlace, value: &MirExpr) -> Result<(), WasmError> {
        match self.place_ref(place)? {
            PlaceRef::Local { idx, .. } => {
                self.emit_scalar(value)?;
                self.code.local_set(idx);
            }
            PlaceRef::Mem { ty, loc } if is_mem(&ty) => {
                let qual = sal_mir::mir::secret_scrub::place_value_qual(self.mir, self.f, place);
                let secret = sal_mir::mir::secret_scrub::zeroing_scrub(self.mir, &ty, &qual).is_some();
                let (tmp, size) = (self.temp_slot(&ty)?, self.mir.size_of(&ty));
                if secret {
                    self.zero_bytes(&tmp, size);
                }
                self.agg_into(value, &tmp)?;
                self.copy_bytes(&tmp, &loc, size);
                if secret {
                    self.zero_bytes(&tmp, size);
                }
            }
            PlaceRef::Mem { ty, loc } => self.store_value(&ty, value, &loc)?,
        }
        Ok(())
    }

    /// Pushes the `i32` truth value of a scalar condition.
    pub fn emit_cond(&mut self, cond: &MirExpr) -> Result<(), WasmError> {
        if wasm_val_type(self.emit_scalar(cond)?) == ValType::I64 {
            self.code.i64_const(0);
            self.code.op(0x52);
        }
        Ok(())
    }

    fn emit_if(&mut self, cond: &MirExpr, then_body: &[MirStmt], else_body: &[MirStmt]) -> Result<(), WasmError> {
        self.emit_cond(cond)?;
        self.code.if_void();
        self.emit_block(then_body)?;
        if !else_body.is_empty() {
            self.code.else_();
            self.emit_block(else_body)?;
        }
        self.code.end();
        Ok(())
    }

    fn emit_while(&mut self, cond: &MirExpr, body: &[MirStmt]) -> Result<(), WasmError> {
        self.code.block_void();
        let exit = self.code.depth();
        self.code.loop_void();
        let head = self.code.depth();
        self.emit_cond(cond)?;
        self.code.op(0x45);
        self.code.br_if(1);
        self.loop_stack.push((exit, head));
        let res = self.emit_block(body);
        self.loop_stack.pop();
        res?;
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    /// `for var in start..end`: bounds evaluated once; the counter never passes `end`, so the
    /// increment cannot overflow, and unsigned bounds use unsigned compares.
    /// Layout: `block $exit (loop (br_if $exit (i >= hi)) (block $cont body) i += 1 (br 0))`.
    fn emit_for_range(&mut self, var: &str, ty: &MirType, start: &MirExpr, end: &MirExpr, body: &[MirStmt]) -> Result<(), WasmError> {
        let Some(scalar @ WasmScalar::Int(width)) = scalar_of(ty) else {
            return self.fail(format!("`for` range bounds must be integers, got {}", type_name(ty)));
        };
        let vty = wasm_val_type(scalar);
        let (counter, hi) = (self.fresh_local(vty), self.fresh_local(vty));
        self.emit_scalar(start)?;
        self.code.local_set(counter);
        self.emit_scalar(end)?;
        self.code.local_set(hi);
        let wide = vty == ValType::I64;
        let lt_op = match (wide, width.is_signed()) {
            (false, true) => 0x48,
            (false, false) => 0x49,
            (true, true) => 0x53,
            (true, false) => 0x54,
        };
        self.code.block_void();
        let exit = self.code.depth();
        self.code.loop_void();
        self.locals.insert(var.to_string(), Binding::Scalar { idx: counter, scalar });
        // @sace-calls for_head
        let (checks, body) = sal_mir::mir::for_head(body);
        self.emit_block(checks)?;
        self.code.local_get(counter);
        self.code.local_get(hi);
        self.code.op(lt_op);
        self.code.op(0x45);
        self.code.br_if(1);
        self.code.block_void();
        let cont = self.code.depth();
        self.loop_stack.push((exit, cont));
        let res = self.emit_block(body);
        self.loop_stack.pop();
        res?;
        self.code.end();
        self.code.local_get(counter);
        if wide {
            self.code.i64_const(1);
            self.code.op(0x7C);
        } else {
            self.code.i32_const(1);
            self.code.op(0x6A);
        }
        self.code.local_set(counter);
        self.code.br(0);
        self.code.end();
        self.code.end();
        Ok(())
    }

    /// `break` / `continue`: branch to the innermost loop's exit / continue block.
    fn emit_loop_exit(&mut self, is_break: bool) -> Result<(), WasmError> {
        let Some(&(exit, cont)) = self.loop_stack.last() else {
            return self.fail("`break` / `continue` outside of a loop");
        };
        let target = if is_break { exit } else { cont };
        self.code.br(self.code.depth().saturating_sub(target));
        Ok(())
    }

    // @sace-calls bind_payload
    // @sace-calls wasm_tag_bytes
    // @sace-calls wasm_load_mem
    /// Scalar (`Int` / `Bool` patterns) or `Choice` (tag + payload bindings) dispatch; arms are
    /// tested in order and the first `_` arm ends the chain (patterns outside the scrutinee
    /// width never match; the rest narrow exactly).
    #[allow(clippy::cast_possible_truncation)]
    // @sace-calls wasm_wide_match
    fn emit_match(&mut self, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), WasmError> {
        if matches!(scrutinee.ty, MirType::Int(sal_core::numeric::IntWidth::Int128 | sal_core::numeric::IntWidth::UInt128)) {
            return super::wide::wasm_wide_match(self, scrutinee, arms);
        }
        let (disc, scalar, base) = if let MirType::Choice(_) = &scrutinee.ty {
            let loc = self.agg_loc(scrutinee)?;
            let off = self.push_loc_base(&loc, 0);
            let tag_bytes = self.wasm_tag_bytes(&scrutinee.ty);
            self.code.wasm_load_mem(ValType::I64, tag_bytes, off);
            (self.fresh_local(ValType::I64), WasmScalar::Int(sal_core::numeric::IntWidth::Int64), Some(loc))
        } else {
            let scalar = self.emit_scalar(scrutinee)?;
            (self.fresh_local(wasm_val_type(scalar)), scalar, None)
        };
        self.code.local_set(disc);
        let wide = wasm_val_type(scalar) == ValType::I64;
        self.code.block_void();
        for arm in arms {
            let expected = match &arm.pattern {
                MirPattern::Wildcard => {
                    self.emit_block(&arm.body)?;
                    self.code.br(0);
                    break;
                }
                MirPattern::Variant { tag, .. } => Some(i128::from(*tag)),
                MirPattern::Int(n) => match scalar {
                    WasmScalar::Int(w) if !w.in_range(*n) => None,
                    _ => Some(*n),
                },
                MirPattern::Bool(b) => Some(i128::from(*b)),
            };
            match expected {
                Some(k) => {
                    self.code.local_get(disc);
                    if wide {
                        self.code.i64_const(k as i64);
                        self.code.op(0x51);
                    } else {
                        self.code.i32_const(k as i32);
                        self.code.op(0x46);
                    }
                }
                None => self.code.i32_const(0),
            }
            self.code.if_void();
            if let (MirPattern::Variant { tag, bindings, .. }, Some(base)) = (&arm.pattern, &base) {
                self.bind_payload(&scrutinee.ty, *tag, bindings, base)?;
            }
            self.emit_block(&arm.body)?;
            self.code.br(1);
            self.code.end();
        }
        self.code.end();
        Ok(())
    }

    // @sace-calls wasm_load_scalar
    /// Copies each bound payload field of variant `tag` out of the scrutinee at `base`.
    fn bind_payload(&mut self, ty: &MirType, tag: i64, bindings: &[sal_mir::mir::MirBinding], base: &MemLoc) -> Result<(), WasmError> {
        let mir = self.mir;
        let MirType::Choice(choice) = ty else { return self.fail("variant pattern on a non-choice scrutinee") };
        let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == tag));
        for b in bindings {
            let Some(field) = variant.and_then(|v| v.fields.iter().find(|f| f.name == b.field)) else {
                return self.fail(format!("unknown payload field `{}` of `{choice}`", b.field));
            };
            let src = base.add_offset(field.offset);
            let binding = if is_mem(&b.ty) {
                let loc = self.temp_slot(&b.ty)?;
                self.copy_bytes(&src, &loc, mir.size_of(&b.ty));
                Binding::Mem { ty: b.ty.clone(), loc }
            } else {
                let Some(scalar) = scalar_of(&b.ty) else { return self.fail("unsupported payload binding type") };
                let off = self.push_loc_base(&src, 0);
                self.wasm_load_scalar(scalar, off);
                let idx = self.fresh_local(wasm_val_type(scalar));
                self.code.local_set(idx);
                Binding::Scalar { idx, scalar }
            };
            self.locals.insert(b.local.clone(), binding);
        }
        Ok(())
    }

    /// Single choke-point for WASM trap cleanup: releases frame-scoped `Decimal128` handles
    /// (when active), restores the linear-memory stack pointer, and traps.
    // @sace-calls trap_exit
    // @sace-calls emit_trap_exit
    pub fn emit_trap_cleanup(&mut self) {
        let exit = self.trap_exit();
        emit_trap_exit(&mut self.code, exit);
    }

    // @sace-calls emit_trap_cleanup
    fn emit_trap_if(&mut self, cond: &MirExpr) -> Result<(), WasmError> {
        self.emit_cond(cond)?;
        self.code.if_void();
        self.emit_trap_cleanup();
        self.code.end();
        Ok(())
    }

    /// Evaluates a discarded expression (aggregates into a scratch slot).
    pub fn emit_expr_stmt(&mut self, e: &MirExpr) -> Result<(), WasmError> {
        if let MirExprKind::Call { callee, args } = &e.kind
            && e.ty == MirType::Unit
        {
            if self.emit_call(callee, args, None)?.is_some() {
                self.code.drop_();
            }
            return Ok(());
        }
        if is_mem(&e.ty) {
            let tmp = self.temp_slot(&e.ty)?;
            return self.agg_into(e, &tmp);
        }
        self.emit_scalar(e)?;
        self.code.drop_();
        Ok(())
    }

    // @sace-calls return_scrub
    // @sace-calls zero_bytes
    /// `Return(local)` just copied a secret aggregate local into `sret`: zero the local's frame
    /// copy now (the result lives on only in the caller's slot).
    fn wasm_return_scrub(&mut self, value: &MirExpr) {
        let MirExprKind::Local(name) = &value.kind else { return };
        if sal_mir::mir::secret_scrub::return_scrub(self.mir, &self.f.name, value).is_none() {
            return;
        }
        if let Some(Binding::Mem { ty, loc: loc @ MemLoc::Frame(_) }) = self.locals.get(name).cloned() {
            self.zero_bytes(&loc, self.mir.size_of(&ty));
        }
    }

    // @sace-calls emit_exit
    // @sace-calls wasm_return_scrub
    fn emit_return(&mut self, value: Option<&MirExpr>) -> Result<(), WasmError> {
        match (self.ret.clone(), value) {
            (RetShape::Void, Some(v)) if !matches!(v.kind, MirExprKind::Zero) => self.emit_expr_stmt(v)?,
            (RetShape::Scalar(_), Some(v)) => {
                self.emit_scalar(v)?;
            }
            (RetShape::Scalar(s), None) => emit_zero_val(&mut self.code, wasm_val_type(s)),
            (RetShape::Sret, Some(v)) => {
                let Some(sret) = self.sret_local else { return self.fail("missing sret pointer for aggregate return") };
                self.agg_into(v, &MemLoc::PtrLocal { idx: sret, offset: 0 })?;
                self.wasm_return_scrub(v);
            }
            _ => {}
        }
        self.emit_exit(value.is_some())
    }

    /// Fallthrough off the end of the body returns zero (or nothing) like `Return(None)`.
    pub fn emit_fallthrough(&mut self) -> Result<(), WasmError> {
        if let RetShape::Scalar(s) = self.ret {
            emit_zero_val(&mut self.code, wasm_val_type(s));
        }
        self.emit_exit(false)
    }

    /// With the scalar result (if any) on the stack: release frame decimals, restore the
    /// shadow stack, and `return`.
    fn emit_exit(&mut self, has_value: bool) -> Result<(), WasmError> {
        if let (RetShape::Scalar(s), Some(_)) = (self.ret.clone(), self.dec_mark) {
            let tmp = self.fresh_local(wasm_val_type(s));
            self.code.local_set(tmp);
            emit_dec_frame_release(self, has_value.then_some(tmp), has_value)?;
            self.restore_stack();
            self.code.local_get(tmp);
        } else {
            emit_dec_frame_release(self, None, has_value)?;
            self.restore_stack();
        }
        self.code.ret();
        Ok(())
    }
}
