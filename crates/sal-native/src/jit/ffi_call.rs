//! SAL 1.1.4 Track D3: Cranelift (AOT; the in-process JIT links only `sal_rt_*`) prototypes
//! and calls of foreign `extern function`s, a mechanical translation of the shared
//! [`sal_mir::lower_abi::ffi`] plan, exactly as `llvm/ffi_call.rs` does (including the
//! `ffi_value_checks` of every value the foreign code wrote back).

use super::JitError;
use super::driver::abi_type;
use super::lower::{Addr, FnLowerer, PlaceRef};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, Signature, Type, Value, types};
use cranelift_frontend::Variable;
use cranelift_module::Module as ClifModule;
use sal_mir::lower_abi::{FfiArgStep, FfiCheck, FfiRetStep, ffi_call_plan, ffi_value_checks};
use sal_mir::mir::ffi_abi::FfiStatus;
use sal_mir::mir::{MirArg, MirExtern, MirModule, MirType, TRAP_BOUNDS, TRAP_CAST};

// @sace-calls ffi_call_plan
// @sace-calls is_ptr_len
// @sace-calls abi_type
/// Fill `sig` with the D3 C ABI of the foreign extern `ext`.
pub(crate) fn clif_ffi_signature(mut sig: Signature, mir: &MirModule, ext: &MirExtern, ptr_ty: Type) -> Signature {
    let plan = ffi_call_plan(mir, ext);
    for step in &plan.params {
        match step {
            FfiArgStep::Scalar(ty) => sig.params.push(AbiParam::new(abi_type(ty, ptr_ty))),
            FfiArgStep::BoolToI64 => sig.params.push(AbiParam::new(abi_type(&MirType::Bool, ptr_ty))),
            view if view.is_ptr_len() => sig.params.extend([AbiParam::new(ptr_ty), AbiParam::new(types::I64)]),
            _ => sig.params.push(AbiParam::new(ptr_ty)),
        }
    }
    match plan.ret {
        FfiRetStep::Void | FfiRetStep::FromSret => {}
        FfiRetStep::DirectScalar | FfiRetStep::CanonicalizeBool => sig.returns.push(AbiParam::new(abi_type(&ext.ret, ptr_ty))),
        FfiRetStep::StatusOption(_) | FfiRetStep::StatusResult(_) => sig.returns.push(AbiParam::new(types::I32)),
    }
    sig
}

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    // @sace-calls ffi_call_plan
    // @sace-calls is_ptr_len
    // @sace-calls status
    // @sace-calls place_ref
    // @sace-calls agg_ptr
    // @sace-calls clif_store_scalar
    // @sace-calls clif_view_parts
    // @sace-calls clif_status_result
    // @sace-calls jit_canonical_bool
    // @sace-calls clif_ffi_validate
    /// Call the foreign extern `callee` (its aggregate result lands in `sret` or a temporary).
    pub fn clif_ffi_call(&mut self, callee: &str, ext: &MirExtern, args: &[MirArg], sret: Option<Value>) -> Result<Value, JitError> {
        let Some(&id) = self.env.func_ids.get(callee) else {
            return self.err(format!("function `{callee}` was not declared"));
        };
        let plan = ffi_call_plan(self.mir(), ext);
        let mut vals = Vec::with_capacity(plan.params.len() + 1);
        let mut writebacks: Vec<(Variable, Value, MirType)> = Vec::new();
        let mut edits: Vec<(Value, MirType)> = Vec::new();
        for ((arg, p), step) in args.iter().zip(&ext.params).zip(&plan.params) {
            let addr = match arg {
                MirArg::Place(place) => match self.place_ref(place)? {
                    (PlaceRef::Mem(addr), _) => addr,
                    (PlaceRef::Var(var), ty) => {
                        let slot = self.new_slot(&ty);
                        let addr = self.addr(Addr::Slot(slot));
                        let cur = self.b.use_var(var);
                        self.clif_store_scalar(&ty, cur, addr);
                        writebacks.push((var, addr, ty));
                        addr
                    }
                },
                MirArg::Value(e) if p.ty.is_aggregate() => self.agg_ptr(e)?,
                MirArg::Value(e) => {
                    let v = self.scalar(e)?;
                    vals.push(v);
                    continue;
                }
            };
            if step.is_ptr_len() {
                let (ptr, len) = self.clif_view_parts(addr, *step == FfiArgStep::StrSlicePtrLen)?;
                vals.extend([ptr, len]);
            } else {
                if *step == FfiArgStep::EditRecordPtr {
                    edits.push((addr, p.ty.clone()));
                }
                vals.push(addr);
            }
        }
        let by_pointer = matches!(plan.ret, FfiRetStep::FromSret | FfiRetStep::StatusOption(_) | FfiRetStep::StatusResult(_));
        let dst = by_pointer.then(|| sret.unwrap_or_else(|| self.temp(&ext.ret)));
        let fref = self.module.declare_func_in_func(id, self.b.func);
        let result = match (plan.ret.status(), dst) {
            (Some(status), Some(dst)) => {
                self.clif_status_result(&ext.ret, status, dst, fref, vals);
                None
            }
            (_, dst) => {
                vals.extend(dst);
                let call = self.b.ins().call(fref, &vals);
                let result = self.b.inst_results(call).first().copied();
                if let Some(dst) = dst {
                    self.clif_ffi_validate(&ext.ret, dst);
                }
                result
            }
        };
        for (addr, ty) in edits {
            self.clif_ffi_validate(&ty, addr);
        }
        for (var, addr, ty) in writebacks {
            let v = self.load(&ty, addr);
            self.b.def_var(var, v);
        }
        Ok(match result {
            Some(v) if plan.ret == FfiRetStep::CanonicalizeBool => self.jit_canonical_bool(v),
            Some(v) => v,
            None => self.b.ins().iconst(types::I64, 0),
        })
    }

    /// `(element pointer, length)` of the view stored at `addr` (a `StrSlice` if `str_view`).
    fn clif_view_parts(&mut self, addr: Value, str_view: bool) -> Result<(Value, Value), JitError> {
        if str_view {
            let handle = self.load_word(addr, 0);
            let start = self.load_word(addr, 8);
            let len = self.load_word(addr, 16);
            let data = self.rt("sal_rt_str_data", &[handle])?;
            return Ok((self.b.ins().iadd(data, start), len));
        }
        let list = self.load_word(addr, 16);
        self.trap_if(list, TRAP_BOUNDS);
        let ptr = self.b.ins().load(self.env.ptr_ty, cranelift_codegen::ir::MemFlagsData::trusted(), addr, 0);
        Ok((ptr, self.load_word(addr, 8)))
    }

    // @sace-calls zero_bytes
    // @sace-calls clif_store_tag
    // @sace-calls narrow_i64
    // @sace-calls clif_ffi_validate
    /// Call through `T *out` into `dst`'s payload, then store the tag (and `Err` code) of the status.
    fn clif_status_result(&mut self, ret: &MirType, status: &FfiStatus, dst: Value, fref: cranelift_codegen::ir::FuncRef, mut vals: Vec<Value>) {
        let size = self.mir().size_of(ret);
        self.zero_bytes(dst, size);
        let out = self.at(dst, status.out.offset);
        vals.push(out);
        let call = self.b.ins().call(fref, &vals);
        let code = self.b.inst_results(call).first().copied().unwrap_or_else(|| self.b.ins().iconst(types::I32, 1));
        let ok = self.b.ins().icmp_imm_s(IntCC::Equal, code, 0);
        let (ok_block, fail_block, join) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().brif(ok, ok_block, &[], fail_block, &[]);
        self.b.switch_to_block(ok_block);
        self.clif_ffi_validate(&status.out.ty, out);
        self.clif_store_tag(ret, status.ok_tag, dst);
        self.b.ins().jump(join, &[]);
        self.b.switch_to_block(fail_block);
        // A failed call leaves no payload behind (`None` / `Err` compare and hash by tag first).
        self.zero_bytes(dst, size);
        self.clif_store_tag(ret, status.fail_tag, dst);
        if let Some(field) = &status.code {
            let wide = self.b.ins().sextend(types::I64, code);
            let v = self.narrow_i64(wide, &field.ty);
            let at = self.at(dst, field.offset);
            self.clif_store_scalar(&field.ty, v, at);
        }
        self.b.ins().jump(join, &[]);
        self.b.switch_to_block(join);
    }

    // @sace-calls ffi_value_checks
    // @sace-calls clif_ffi_checks
    /// Trap (`TRAP_CAST`) unless the `ty` value foreign code wrote at `addr` is valid SAL data.
    fn clif_ffi_validate(&mut self, ty: &MirType, addr: Value) {
        let checks = ffi_value_checks(self.mir(), ty);
        self.clif_ffi_checks(&checks, addr);
    }

    // @sace-calls clif_load_tag
    // @sace-calls trap_if
    /// Emit `checks` against the value at `base` (array elements in a counted loop).
    fn clif_ffi_checks(&mut self, checks: &[FfiCheck], base: Value) {
        for check in checks {
            match check {
                FfiCheck::Tag { offset, ty, variants } => {
                    let at = self.at(base, *offset);
                    let tag = self.clif_load_tag(ty, at);
                    let bad = self.b.ins().icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, tag, i64::try_from(*variants).unwrap_or(i64::MAX));
                    self.trap_if(bad, TRAP_CAST);
                }
                FfiCheck::Array { offset, len, stride, each } => {
                    let start = self.at(base, *offset);
                    let (head, body, done) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
                    let i = self.b.append_block_param(head, types::I64);
                    let zero = self.b.ins().iconst(types::I64, 0);
                    self.b.ins().jump(head, &[zero.into()]);
                    self.b.switch_to_block(head);
                    let more = self.b.ins().icmp_imm_s(IntCC::UnsignedLessThan, i, i64::try_from(*len).unwrap_or(i64::MAX));
                    self.b.ins().brif(more, body, &[], done, &[]);
                    self.b.switch_to_block(body);
                    let off = self.b.ins().imul_imm_s(i, i64::from(*stride));
                    let elem = self.b.ins().iadd(start, off);
                    self.clif_ffi_checks(each, elem);
                    let next = self.b.ins().iadd_imm_s(i, 1);
                    self.b.ins().jump(head, &[next.into()]);
                    self.b.switch_to_block(done);
                }
            }
        }
    }
}
