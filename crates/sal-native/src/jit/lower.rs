//! Per-function `SAL-MIR` -> Cranelift IR lowering shared by the JIT and the AOT object backend.
//!
//! Scalar locals live in SSA [`Variable`]s; aggregates (records, choices, arrays, views) live
//! in 8-byte-aligned stack slots or behind incoming parameter pointers, using the exact
//! `MirRecord` / `MirChoice` byte offsets. Aggregates are passed by address and returned
//! through a trailing `sret` pointer (the call itself returns `i64 0`). Traps branch to one
//! shared block per code: an AOT hardware trap, or (JIT) the runtime's sticky error flag plus
//! an immediate zero return that every caller propagates.

use super::builtins::{BuiltinCache, clif_rt_sig};
use super::driver::{ClifTargetMode, abi_type, scalar_type};
use super::JitError;
use super::arrays::clif_mem_bytes;
use sal_mir::mir::{MirDecFrame, MirExpr, MirFunction, MirModule, MirPlace, MirStmt, MirType};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, Function, InstBuilder, MemFlagsData, StackSlot, StackSlotData, StackSlotKind, TrapCode, Type, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Module as ClifModule};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};

/// Module-wide lowering inputs.
pub(crate) struct LowerEnv<'a> {
    pub mir: &'a MirModule,
    pub func_ids: &'a BTreeMap<String, FuncId>,
    pub ptr_ty: Type,
    pub frontend_config: TargetFrontendConfig,
    pub mode: ClifTargetMode,
    /// Functions that can reach themselves through calls: each gets a stack guard on entry.
    pub recursive: &'a BTreeSet<String>,
}

/// Where a memory-resident value lives.
#[derive(Debug, Clone, Copy)]
pub(crate) enum Addr {
    Slot(StackSlot),
    Ptr(Value),
}

/// Storage of a local: an SSA variable (scalars) or memory (aggregates, `edit` scalars).
#[derive(Debug, Clone, Copy)]
pub(crate) enum Local {
    Var(Variable),
    Mem(Addr),
}

/// Resolved assignable place.
#[derive(Debug, Clone, Copy)]
pub(crate) enum PlaceRef {
    Var(Variable),
    Mem(Value),
}

pub(crate) struct FnLowerer<'a, 'b, 'c, M: ClifModule> {
    pub env: &'a LowerEnv<'a>,
    pub f: &'a MirFunction,
    pub b: &'b mut FunctionBuilder<'c>,
    pub module: &'b mut M,
    pub cache: &'b mut BuiltinCache,
    pub locals: BTreeMap<String, (Local, MirType)>,
    pub terminated: bool,
    /// Innermost-last `(break target, continue target)` blocks of the enclosing loops.
    pub loop_stack: Vec<(Block, Block)>,
    sret: Option<Value>,
    dec_mark: Option<Value>,
    trap_blocks: BTreeMap<u8, Block>,
}

/// Cranelift trap code reported by an AOT hardware trap for a `TRAP_*` code.
fn trap_code(code: u8) -> TrapCode {
    match code {
        sal_mir::mir::TRAP_DIV_ZERO => TrapCode::INTEGER_DIVISION_BY_ZERO,
        sal_mir::mir::TRAP_CAST => TrapCode::BAD_CONVERSION_TO_INTEGER,
        sal_mir::mir::TRAP_BOUNDS => TrapCode::HEAP_OUT_OF_BOUNDS,
        sal_mir::mir::TRAP_CONTRACT => TrapCode::user(4).unwrap_or(TrapCode::INTEGER_OVERFLOW),
        sal_mir::mir::TRAP_ASSERT => TrapCode::user(6).unwrap_or(TrapCode::INTEGER_OVERFLOW),
        _ => TrapCode::INTEGER_OVERFLOW,
    }
}

/// Pseudo trap code of the JIT "callee already reported an error" exit.
const BAIL: u8 = 0;

// @sace-calls emit_return
// @sace-calls bind_params
// @sace-calls finish_traps
// @sace-calls clif_stack_guard
/// Lower one `SAL-MIR` function into `func` (whose signature is already set).
pub(crate) fn lower_function<M: ClifModule>(
    func: &mut Function,
    fn_ctx: &mut FunctionBuilderContext,
    module: &mut M,
    env: &LowerEnv<'_>,
    cache: &mut BuiltinCache,
    f: &MirFunction,
) -> Result<(), JitError> {
    let mut b = FunctionBuilder::new(func, fn_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    let params = b.block_params(entry).to_vec();
    let mut l = FnLowerer {
        env, f, b: &mut b, module, cache,
        locals: BTreeMap::new(), terminated: false, loop_stack: Vec::new(),
        sret: if f.ret.is_aggregate() { params.get(f.params.len()).copied() } else { None },
        dec_mark: None, trap_blocks: BTreeMap::new(),
    };
    l.bind_params(&params)?;
    if env.recursive.contains(&f.name) {
        l.clif_stack_guard()?;
    }
    if f.dec_frame != MirDecFrame::Skip {
        l.dec_mark = Some(l.rt("sal_rt_dec_mark", &[])?);
    }
    l.stmts(&f.body)?;
    if !l.terminated {
        l.emit_return(None)?;
    }
    l.finish_traps()?;
    b.seal_all_blocks();
    b.finalize(env.frontend_config);
    Ok(())
}

impl<'a, M: ClifModule> FnLowerer<'a, '_, '_, M> {
    pub fn err<T>(&self, msg: impl Into<String>) -> Result<T, JitError> {
        Err(JitError::Lower { function: self.f.name.clone(), message: msg.into() })
    }

    pub fn mir(&self) -> &'a MirModule {
        self.env.mir
    }

    fn bind_params(&mut self, params: &[Value]) -> Result<(), JitError> {
        let f = self.f;
        for (p, &incoming) in f.params.iter().zip(params) {
            let local = if p.ty.is_aggregate() && p.mode == ParamMode::Take {
                let slot = self.new_slot(&p.ty);
                let dst = self.addr(Addr::Slot(slot));
                self.copy_bytes(incoming, dst, self.mir().size_of(&p.ty));
                Local::Mem(Addr::Slot(slot))
            } else if p.ty.is_aggregate() || p.mode == ParamMode::Edit {
                Local::Mem(Addr::Ptr(incoming))
            } else {
                // A C caller may pass any word for `true` (`2`, `256`): canonicalize to 0 / 1,
                // or `not b`, `b == true`, a byte store and an exhaustive `match` disagree.
                // @sace-calls jit_canonical_bool
                let incoming = if p.ty == MirType::Bool { self.jit_canonical_bool(incoming) } else { incoming };
                let var = self.b.declare_var(scalar_type(&p.ty));
                self.b.def_var(var, incoming);
                Local::Var(var)
            };
            self.locals.insert(p.name.clone(), (local, p.ty.clone()));
        }
        if params.len() < f.params.len() {
            return self.err("signature has fewer parameters than the function");
        }
        Ok(())
    }

    // @sace-calls zero_bytes
    /// Align wide scalars and aggregates naturally. Clear aggregate padding before word copies.
    pub fn new_slot(&mut self, ty: &MirType) -> StackSlot {
        let size = self.mir().size_of(ty).max(8);
        let shift = if self.mir().align_of(ty) > 8 { 4 } else { 3 };
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, size, shift));
        if ty.is_aggregate() {
            let dst = self.b.ins().stack_addr(self.env.ptr_ty, slot, 0);
            self.zero_bytes(dst, size);
        }
        slot
    }

    pub fn addr(&mut self, a: Addr) -> Value {
        match a {
            Addr::Slot(slot) => self.b.ins().stack_addr(self.env.ptr_ty, slot, 0),
            Addr::Ptr(v) => v,
        }
    }

    /// Address of a fresh temporary slot for one `ty` value.
    pub fn temp(&mut self, ty: &MirType) -> Value {
        let slot = self.new_slot(ty);
        self.addr(Addr::Slot(slot))
    }

    pub fn at(&mut self, base: Value, offset: u32) -> Value {
        if offset == 0 { base } else { self.b.ins().iadd_imm_s(base, i64::from(offset)) }
    }

    // @sace-calls clif_uload
    // @sace-calls clif_mem_bytes
    // @sace-calls jit_canonical_bool
    /// Load a scalar `ty` at its memory width; a `Bool` byte (any value from C) becomes `!= 0`.
    pub fn load(&mut self, ty: &MirType, ptr: Value) -> Value {
        let v = self.clif_uload(scalar_type(ty), clif_mem_bytes(ty), ptr, 0);
        if *ty == MirType::Bool { self.jit_canonical_bool(v) } else { v }
    }

    pub fn load_word(&mut self, ptr: Value, offset: i32) -> Value {
        self.b.ins().load(types::I64, MemFlagsData::trusted(), ptr, offset)
    }

    pub fn store(&mut self, v: Value, ptr: Value, offset: i32) {
        self.b.ins().store(MemFlagsData::trusted(), v, ptr, offset);
    }

    /// Function result ABI type (aggregates return `i64 0`).
    fn ret_abi(&self) -> Type {
        abi_type(&self.f.ret, types::I64)
    }

    /// Branch to the shared trap block of `code` when `cond` is non-zero.
    pub fn trap_if(&mut self, cond: Value, code: u8) {
        let next = self.b.create_block();
        let trap = *self.trap_blocks.entry(code).or_insert_with(|| self.b.create_block());
        self.b.ins().brif(cond, trap, &[], next, &[]);
        self.b.switch_to_block(next);
    }

    /// Trap (AOT) or return (JIT, flag kept) if the runtime's sticky error flag is set.
    pub fn check_rt_error(&mut self) -> Result<(), JitError> {
        let flag = self.rt("sal_rt_has_arith_error", &[])?;
        let code = if self.env.mode == ClifTargetMode::Jit { BAIL } else { sal_mir::mir::TRAP_OVERFLOW };
        self.trap_if(flag, code);
        Ok(())
    }

    // @sace-calls ret_abi
    /// Fill every trap block used by this function.
    fn finish_traps(&mut self) -> Result<(), JitError> {
        let blocks = std::mem::take(&mut self.trap_blocks);
        for (code, block) in blocks {
            self.b.switch_to_block(block);
            match self.env.mode {
                ClifTargetMode::Aot => {
                    self.b.ins().trap(trap_code(code));
                }
                ClifTargetMode::Jit => {
                    if code != BAIL {
                        let code = self.b.ins().iconst(types::I64, i64::from(code));
                        self.rt("sal_rt_set_trap", &[code])?;
                    }
                    let zero = self.zero_of(self.ret_abi());
                    self.b.ins().return_(&[zero]);
                }
            }
        }
        Ok(())
    }

    pub fn zero_of(&mut self, ty: Type) -> Value {
        match ty {
            types::I128 => self.wide_const(0),
            types::F32 => self.b.ins().f32const(0.0),
            types::F64 => self.b.ins().f64const(0.0),
            other => self.b.ins().iconst(other, 0),
        }
    }

    // @sace-calls clif_rt_sig
    // @sace-calls rt_typed
    /// Call the `sal_rt_*` runtime `symbol` with its `RT_MANIFEST` C signature.
    pub fn rt(&mut self, symbol: &str, args: &[Value]) -> Result<Value, JitError> {
        let Some((params, ret)) = clif_rt_sig(symbol, self.env.ptr_ty) else {
            return self.err(format!("`{symbol}` is not a value-returning RT_MANIFEST runtime symbol"));
        };
        self.rt_typed(symbol, args, &params, ret)
    }

    pub fn lower_err(&self, message: String) -> JitError {
        JitError::Lower { function: self.f.name.clone(), message }
    }

    pub fn stmts(&mut self, stmts: &[MirStmt]) -> Result<(), JitError> {
        for stmt in stmts {
            if self.terminated {
                break;
            }
            self.stmt(stmt)?;
        }
        Ok(())
    }

    // @sace-calls emit_if
    // @sace-calls emit_while
    // @sace-calls emit_for_range
    // @sace-calls emit_loop_exit
    // @sace-calls emit_match
    // @sace-calls lower_array_set
    // @sace-calls emit_drop
    // @sace-calls assign
    // @sace-calls clif_bind_scalar
    fn stmt(&mut self, stmt: &MirStmt) -> Result<(), JitError> {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                let local = if ty.is_aggregate() {
                    let slot = self.new_slot(ty);
                    let dst = self.addr(Addr::Slot(slot));
                    self.write_agg(value, dst)?;
                    Local::Mem(Addr::Slot(slot))
                } else {
                    self.clif_bind_scalar(name, ty, value)?
                };
                self.locals.insert(name.clone(), (local, ty.clone()));
            }
            MirStmt::Assign { place, value } => self.assign(place, value)?,
            MirStmt::If { cond, then_body, else_body } => self.emit_if(cond, then_body, else_body)?,
            MirStmt::While { cond, body } => self.emit_while(cond, body)?,
            MirStmt::ForRange { var, ty, start, end, body } => self.emit_for_range(var, ty, start, end, body)?,
            MirStmt::Break => self.emit_loop_exit(true)?,
            MirStmt::Continue => self.emit_loop_exit(false)?,
            MirStmt::ArraySet { place, index, value } => self.lower_array_set(place, index, value)?,
            MirStmt::Match { scrutinee, arms } => self.emit_match(scrutinee, arms)?,
            MirStmt::TrapIf { cond, code } => {
                let c = self.scalar(cond)?;
                self.trap_if(c, *code);
            }
            MirStmt::Return(value) => self.emit_return(value.as_ref())?,
            MirStmt::Expr(e) if e.ty.is_aggregate() => {
                let tmp = self.temp(&e.ty);
                self.write_agg(e, tmp)?;
            }
            MirStmt::Expr(e) => {
                self.scalar(e)?;
            }
            MirStmt::Drop(place) => self.emit_drop(place)?,
        }
        Ok(())
    }

    /// Resolve `place` to its variable or address.
    pub fn place_ref(&mut self, place: &MirPlace) -> Result<(PlaceRef, MirType), JitError> {
        let Some((local, mut ty)) = self.locals.get(&place.local).cloned() else {
            return self.err(format!("unknown place root `{}`", place.local));
        };
        let mut addr = match local {
            Local::Var(var) if place.fields.is_empty() => return Ok((PlaceRef::Var(var), ty)),
            Local::Var(_) => return self.err(format!("field path on scalar local `{}`", place.local)),
            Local::Mem(a) => self.addr(a),
        };
        for field in &place.fields {
            let Some(f) = self.mir().record_field(&ty, field) else {
                return self.err(format!("unknown field `.{field}`"));
            };
            let (offset, fty) = (f.offset, f.ty.clone());
            addr = self.at(addr, offset);
            ty = fty;
        }
        Ok((PlaceRef::Mem(addr), ty))
    }

    /// Address of a memory-resident place (scalar SSA locals have none).
    pub fn place_addr(&mut self, place: &MirPlace) -> Result<(Value, MirType), JitError> {
        match self.place_ref(place)? {
            (PlaceRef::Mem(addr), ty) => Ok((addr, ty)),
            (PlaceRef::Var(_), _) => self.err(format!("place `{}` has no address", place.local)),
        }
    }

    // @sace-calls clif_store_scalar
    pub fn write_place(&mut self, pref: PlaceRef, ty: &MirType, v: Value) {
        match pref {
            PlaceRef::Var(var) => self.b.def_var(var, v),
            PlaceRef::Mem(addr) => self.clif_store_scalar(ty, v, addr),
        }
    }

    // @sace-calls write_place
    // @sace-calls clif_assign_scrub
    fn assign(&mut self, place: &MirPlace, value: &MirExpr) -> Result<(), JitError> {
        let (pref, ty) = self.place_ref(place)?;
        match pref {
            PlaceRef::Mem(addr) if ty.is_aggregate() => {
                let tmp = self.temp(&ty);
                self.write_agg(value, tmp)?;
                self.copy_bytes(tmp, addr, self.mir().size_of(&ty));
                self.clif_assign_scrub(place, tmp, &ty)?;
            }
            _ => {
                let v = self.scalar(value)?;
                self.write_place(pref, &ty, v);
            }
        }
        Ok(())
    }

    // @sace-calls clif_store_scalar
    /// Store `value` (of type `ty`) at `addr`.
    pub fn store_value(&mut self, ty: &MirType, value: &MirExpr, addr: Value) -> Result<(), JitError> {
        if ty.is_aggregate() {
            return self.write_agg(value, addr);
        }
        let v = self.scalar(value)?;
        self.clif_store_scalar(ty, v, addr);
        Ok(())
    }

    // @sace-calls keep_frame_decimals
    // @sace-calls clif_return_scrub
    pub fn emit_return(&mut self, value: Option<&MirExpr>) -> Result<(), JitError> {
        let f = self.f;
        let ret_val = if f.ret.is_aggregate() {
            if let (Some(v), Some(sret)) = (value, self.sret) {
                self.write_agg(v, sret)?;
                self.clif_return_scrub(v)?;
            }
            self.b.ins().iconst(types::I64, 0)
        } else {
            match value {
                Some(v) => self.scalar(v)?,
                None => self.zero_of(scalar_type(&f.ret)),
            }
        };
        if let Some(mark) = self.dec_mark {
            for name in &f.keep_decimals {
                if let Some((Local::Mem(a), ty)) = self.locals.get(name).cloned() {
                    let addr = self.addr(a);
                    self.keep_frame_decimals(addr, &ty)?;
                }
            }
            if let (Some(_), Some(sret)) = (value, self.sret) {
                self.keep_frame_decimals(sret, &f.ret)?;
            }
            let keep = if f.dec_frame == MirDecFrame::KeepReturn && value.is_some() {
                ret_val
            } else {
                self.b.ins().iconst(types::I64, -1)
            };
            self.rt("sal_rt_dec_release_from", &[mark, keep])?;
        }
        self.b.ins().return_(&[ret_val]);
        self.terminated = true;
        Ok(())
    }

    /// `true` iff integer `v` is non-zero, as an `i8` flag.
    pub fn is_nonzero(&mut self, v: Value) -> Value {
        self.b.ins().icmp_imm_s(IntCC::NotEqual, v, 0)
    }

    // @sace-calls is_nonzero
    /// A `Bool` word from foreign code (`!= 0`) as the canonical `i64` 0 / 1.
    pub fn jit_canonical_bool(&mut self, v: Value) -> Value {
        let nz = self.is_nonzero(v);
        self.b.ins().uextend(types::I64, nz)
    }
}
