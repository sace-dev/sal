//! Checked C entry points for Cranelift AOT objects, driven by the shared
//! [`crate::plan::entry::EntryGuardPlan`] (identical to `llvm/slice_entry.rs`).

use crate::jit::JitError;
use crate::jit::driver::{Declared, compile_and_define_functions, declare_mir, mir_signature};
use crate::plan::entry::{EntryAddr, EntrySpan, EntryTarget, entry_guard_plan, entry_needs_checks};
use crate::plan::linkage::{internal_fn_symbol, reserved_export_error};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Function, InstBuilder, MemFlagsData, TrapCode, Type, UserFuncName, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module as ClifModule};
use sal_mir::mir::{EntryExports, MirFunction, MirLinkage, MirModule, mangle_symbol};

// @sace-calls declare_mir
// @sace-calls mir_signature
// @sace-calls mangle_symbol
// @sace-calls entry_needs_checks
// @sace-calls internal_fn_symbol
// @sace-calls reserved_export_error
/// Declare every extern and function; checked exports get a `Local` body under
/// `.sal.body.<symbol>` plus an `Export` guard. Non-entry and [`MirLinkage::Internal`] functions
/// are `Local` (reserved names become `.sal.fn.<symbol>`); exporting a reserved C symbol errors.
pub(super) fn declare_aot<M: ClifModule>(module: &mut M, mir: &MirModule, ptr_ty: Type, entries: Option<&[&str]>) -> Result<(Declared, Vec<(usize, FuncId)>), JitError> {
    let externs_only = MirModule {
        units: mir.units.clone(),
        records: mir.records.clone(),
        choices: mir.choices.clone(),
        externs: mir.externs.clone(),
        functions: Vec::new(),
        scrubs: mir.scrubs.clone(),
        excl_cow: sal_mir::excl_cow::ExclCow::default(),
    };
    let mut declared = declare_mir(module, &externs_only, ptr_ty, |_| true)?;
    let exported = entries.map(|roots| EntryExports::from_entries(roots, mir.functions.iter().map(|f| f.name.as_str())));
    let mut guards = Vec::new();
    for (idx, f) in mir.functions.iter().enumerate() {
        let sig = mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty);
        let symbol = mangle_symbol(&f.name);
        let declare = |module: &mut M, name: &str, linkage: Linkage| {
            module.declare_function(name, linkage, &sig).map_err(|e| JitError::Module(format!("declare `{}`: {e}", f.name)))
        };
        let is_internal = f.linkage == MirLinkage::Internal || exported.as_ref().is_some_and(|x| x.fn_is_internal(&f.name));
        if is_internal {
            let local = declare(module, &internal_fn_symbol(symbol), Linkage::Local)?;
            declared.func_ids.insert(f.name.clone(), local);
            continue;
        }
        if let Some(message) = reserved_export_error(&f.name) {
            return Err(JitError::Lower { function: f.name.clone(), message });
        }
        let body = if entry_needs_checks(f, EntryTarget::Native) {
            guards.push((idx, declare(module, &symbol, Linkage::Export)?));
            declare(module, &format!(".sal.body.{symbol}"), Linkage::Local)?
        } else {
            declare(module, &symbol, Linkage::Export)?
        };
        declared.func_ids.insert(f.name.clone(), body);
        declared.exports.push(symbol);
    }
    Ok((declared, guards))
}

/// One foreign byte range `[start, end)`; `nonempty` is `None` for fixed objects.
struct AotSpan {
    start: Value,
    end: Value,
    nonempty: Option<Value>,
}

/// Trap (`TRAP_OVERFLOW`, an `INTEGER_OVERFLOW` hardware trap) when `cond` is non-zero.
fn aot_trap_if(b: &mut FunctionBuilder<'_>, cond: Value) {
    let (fail, ok) = (b.create_block(), b.create_block());
    b.ins().brif(cond, fail, &[], ok, &[]);
    b.switch_to_block(fail);
    b.seal_block(fail);
    b.ins().trap(TrapCode::INTEGER_OVERFLOW);
    b.switch_to_block(ok);
    b.seal_block(ok);
}

// @sace-calls aot_trap_if
/// A fixed object of `size` bytes at `addr` must be non-null and not wrap the address space.
fn aot_fixed_span(b: &mut FunctionBuilder<'_>, addr: Value, size: u32) -> AotSpan {
    let null = b.ins().icmp_imm_s(IntCC::Equal, addr, 0);
    aot_trap_if(b, null);
    let end = b.ins().iadd_imm_s(addr, i64::from(size));
    let wrapped = b.ins().icmp(IntCC::UnsignedLessThan, end, addr);
    aot_trap_if(b, wrapped);
    AotSpan { start: addr, end, nonempty: None }
}

// @sace-calls aot_trap_if
/// The `{ base, len, list }` view at `addr`: no `List` handle, `len` in `0..=i64::MAX / stride`,
/// non-null when non-empty, and `base + len * stride` not wrapping.
fn aot_slice_span(b: &mut FunctionBuilder<'_>, addr: Value, stride: u32) -> AotSpan {
    let base = b.ins().load(types::I64, MemFlagsData::new(), addr, 0);
    let len = b.ins().load(types::I64, MemFlagsData::new(), addr, 8);
    let list = b.ins().load(types::I64, MemFlagsData::new(), addr, 16);
    let foreign_list = b.ins().icmp_imm_s(IntCC::NotEqual, list, 0);
    aot_trap_if(b, foreign_list);
    let limit = i64::MAX / i64::from(stride.max(1));
    let invalid = b.ins().icmp_imm_s(IntCC::UnsignedGreaterThan, len, limit);
    aot_trap_if(b, invalid);
    let nonempty = b.ins().icmp_imm_s(IntCC::NotEqual, len, 0);
    let null = b.ins().icmp_imm_s(IntCC::Equal, base, 0);
    let missing = b.ins().band(nonempty, null);
    aot_trap_if(b, missing);
    let bytes = b.ins().imul_imm_u(len, i64::from(stride));
    let end = b.ins().iadd(base, bytes);
    let wrapped = b.ins().icmp(IntCC::UnsignedLessThan, end, base);
    aot_trap_if(b, wrapped);
    AotSpan { start: base, end, nonempty: Some(nonempty) }
}

// @sace-calls aot_trap_if
/// The `StrSlice` at `addr`: `start` and `len` non-negative and `start + len` not overflowing.
fn aot_check_string(b: &mut FunctionBuilder<'_>, addr: Value) {
    let start = b.ins().load(types::I64, MemFlagsData::new(), addr, 8);
    let len = b.ins().load(types::I64, MemFlagsData::new(), addr, 16);
    let combined = b.ins().bor(start, len);
    let negative = b.ins().icmp_imm_s(IntCC::SignedLessThan, combined, 0);
    aot_trap_if(b, negative);
    let sum = b.ins().iadd(start, len);
    let overflow = b.ins().icmp_imm_s(IntCC::SignedLessThan, sum, 0);
    aot_trap_if(b, overflow);
}

// @sace-calls aot_trap_if
/// Trap when two non-empty spans intersect.
fn aot_reject_overlap(b: &mut FunctionBuilder<'_>, x: &AotSpan, y: &AotSpan) {
    let left = b.ins().icmp(IntCC::UnsignedLessThan, x.start, y.end);
    let right = b.ins().icmp(IntCC::UnsignedLessThan, y.start, x.end);
    let mut overlap = b.ins().band(left, right);
    for flag in [x.nonempty, y.nonempty].into_iter().flatten() {
        overlap = b.ins().band(overlap, flag);
    }
    aot_trap_if(b, overlap);
}

// @sace-calls entry_guard_plan
// @sace-calls aot_fixed_span
// @sace-calls aot_slice_span
// @sace-calls aot_check_string
// @sace-calls aot_reject_overlap
/// Validate every foreign view of `f` (block params `args`) and reject forbidden overlaps.
fn aot_guard_views(b: &mut FunctionBuilder<'_>, mir: &MirModule, f: &MirFunction, args: &[Value]) {
    let plan = entry_guard_plan(mir, f, EntryTarget::Native);
    let mut spans = Vec::with_capacity(plan.spans.len());
    for spec in &plan.spans {
        let span = match *spec {
            EntrySpan::Fixed { at, size, .. } => {
                let idx = match at { EntryAddr::Param(i) => i, EntryAddr::Sret => f.params.len() };
                let Some(&addr) = args.get(idx) else { continue };
                aot_fixed_span(b, addr, size)
            }
            EntrySpan::Slice { param, stride, .. } => {
                let Some(&addr) = args.get(param) else { continue };
                aot_slice_span(b, addr, stride)
            }
        };
        spans.push(span);
    }
    for &idx in &plan.strings {
        if let Some(&addr) = args.get(idx) {
            aot_check_string(b, addr);
        }
    }
    for &(i, j) in &plan.overlaps {
        if let (Some(x), Some(y)) = (spans.get(i), spans.get(j)) {
            aot_reject_overlap(b, x, y);
        }
    }
}

// @sace-calls mir_signature
// @sace-calls aot_guard_views
// @sace-calls compile_and_define_functions
/// Define every guard declared by [`declare_aot`]: validate, then call the private body.
pub(super) fn define_aot_guards<M: ClifModule>(
    module: &mut M,
    mir: &MirModule,
    declared: &Declared,
    guards: &[(usize, FuncId)],
    ptr_ty: Type,
    frontend_config: TargetFrontendConfig,
) -> Result<(), JitError> {
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut lowered = Vec::with_capacity(guards.len());
    for &(idx, guard) in guards {
        let Some(f) = mir.functions.get(idx) else { continue };
        let Some(&body) = declared.func_ids.get(&f.name) else {
            return Err(JitError::FunctionNotFound(f.name.clone()));
        };
        let mut func = Function::with_name_signature(
            UserFuncName::user(0, guard.as_u32()),
            mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty),
        );
        let mut b = FunctionBuilder::new(&mut func, &mut fn_ctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let args = b.block_params(entry).to_vec();
        aot_guard_views(&mut b, mir, f, &args);
        let callee = module.declare_func_in_func(body, b.func);
        let call = b.ins().call(callee, &args);
        let results = b.inst_results(call).to_vec();
        b.ins().return_(&results);
        b.finalize(frontend_config);
        lowered.push((guard, format!("entry guard `{}`", f.name), func));
    }
    compile_and_define_functions(module, lowered)
}
