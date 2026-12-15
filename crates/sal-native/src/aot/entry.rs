//! Checked C entry points for Cranelift AOT objects, mirroring `llvm/slice_entry.rs`: an export
//! that takes a slice, or a writable by-address argument next to another span, is emitted as a
//! guard under the public symbol that validates every foreign view and then calls the private
//! `.sal.body.<symbol>` implementation. SAL-to-SAL calls target that body directly: they already
//! obey MVS. A hostile C caller (NULL or wrapping views, negative lengths, `List` handles, or
//! a writable span overlapping any other span) gets a clean `TRAP_OVERFLOW` trap instead of a
//! segfault or a silent write into its read-only input.

use crate::jit::JitError;
use crate::jit::driver::{Declared, declare_mir, mir_signature};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MemFlagsData, TrapCode, Type, Value, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module as ClifModule};
use sal_core::ast::ParamMode;
use sal_mir::mir::{MirFunction, MirLinkage, MirModule, MirType, mangle_symbol};

/// `true` if the parameter is passed by address (as in the LLVM backend's `by_pointer`).
fn aot_by_pointer(mode: ParamMode, ty: &MirType) -> bool {
    mode == ParamMode::Edit || ty.is_aggregate()
}

// @sace-calls aot_by_pointer
/// LLVM's `checked` rule: a writable by-address argument among two or more spans, or any view.
pub(super) fn aot_needs_entry_checks(f: &MirFunction) -> bool {
    let mut writable = f.ret.is_aggregate();
    let mut spans = usize::from(writable);
    for p in f.params.iter().filter(|p| aot_by_pointer(p.mode, &p.ty)) {
        writable |= p.mode == ParamMode::Edit;
        spans += 1 + usize::from(matches!(p.ty, MirType::Slice(_)));
    }
    (writable && spans >= 2) || f.params.iter().any(|p| matches!(p.ty, MirType::Slice(_) | MirType::StrSlice))
}

// @sace-calls declare_mir
// @sace-calls mir_signature
// @sace-calls mangle_symbol
// @sace-calls aot_needs_entry_checks
// @sace-calls internal_fn_symbol
// @sace-calls reserved_export_error
/// Declare every extern and function; checked exports get a `Local` body under
/// `.sal.body.<symbol>` (what SAL calls resolve to) plus an `Export` guard, returned with the
/// index of its function. Every [`MirLinkage::Internal`] function (synthesized helpers and
/// `--proofs` clones) and, with `entries`, every non-entry function is `Local` (two SAL objects link into one binary; a reserved name is
/// renamed `.sal.fn.<symbol>`); exporting a reserved C symbol (`memset`, `malloc`) is an error.
pub(super) fn declare_aot<M: ClifModule>(module: &mut M, mir: &MirModule, ptr_ty: Type, entries: Option<&[&str]>) -> Result<(Declared, Vec<(usize, FuncId)>), JitError> {
    let externs_only = MirModule {
        units: mir.units.clone(),
        records: mir.records.clone(),
        choices: mir.choices.clone(),
        externs: mir.externs.clone(),
        functions: Vec::new(),
        scrubs: mir.scrubs.clone(),
    };
    let mut declared = declare_mir(module, &externs_only, ptr_ty, |_| true)?;
    let mut guards = Vec::new();
    for (idx, f) in mir.functions.iter().enumerate() {
        let sig = mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty);
        let symbol = mangle_symbol(&f.name);
        let declare = |module: &mut M, name: &str, linkage: Linkage| {
            module.declare_function(name, linkage, &sig).map_err(|e| JitError::Module(format!("declare `{}`: {e}", f.name)))
        };
        let root = entries.is_none_or(|roots| roots.iter().any(|&r| r == f.name || r == symbol));
        if f.linkage == MirLinkage::Internal || !root {
            let local = declare(module, &crate::aot::internal_fn_symbol(symbol), Linkage::Local)?;
            declared.func_ids.insert(f.name.clone(), local);
            continue;
        }
        if let Some(message) = crate::aot::reserved_export_error(&f.name) {
            return Err(JitError::Lower { function: f.name.clone(), message });
        }
        let body = if aot_needs_entry_checks(f) {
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
    edit: bool,
}

/// Trap (`TRAP_OVERFLOW`, an `INTEGER_OVERFLOW` hardware trap) when `cond` is non-zero.
fn aot_trap_if(b: &mut FunctionBuilder<'_>, cond: Value) {
    b.ins().trapnz(cond, TrapCode::INTEGER_OVERFLOW);
}

// @sace-calls aot_trap_if
/// A fixed object of `size` bytes at `addr`: non-NULL and not wrapping the address space.
fn aot_fixed_span(b: &mut FunctionBuilder<'_>, addr: Value, size: u32, edit: bool) -> AotSpan {
    let null = b.ins().icmp_imm_s(IntCC::Equal, addr, 0);
    aot_trap_if(b, null);
    let end = b.ins().iadd_imm_u(addr, i64::from(size));
    let wrapped = b.ins().icmp(IntCC::UnsignedLessThan, end, addr);
    aot_trap_if(b, wrapped);
    AotSpan { start: addr, end, nonempty: None, edit }
}

// @sace-calls aot_trap_if
/// The `{ base, len, list }` view at `addr`: no runtime `List` handle, `len <= i64::MAX /
/// stride` (negative lengths included), no NULL base with a non-zero length, no wrapping end.
fn aot_slice_span(b: &mut FunctionBuilder<'_>, addr: Value, stride: u32, edit: bool) -> AotSpan {
    let word = |b: &mut FunctionBuilder<'_>, off: i32| b.ins().load(types::I64, MemFlagsData::new(), addr, off);
    let (base, len, list) = (word(b, 0), word(b, 8), word(b, 16));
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
    AotSpan { start: base, end, nonempty: Some(nonempty), edit }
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

// @sace-calls aot_by_pointer
// @sace-calls aot_fixed_span
// @sace-calls aot_slice_span
// @sace-calls aot_check_string
// @sace-calls aot_reject_overlap
/// Validate every foreign view of `f` (block params `args`) and collect the spans to compare.
fn aot_guard_views(b: &mut FunctionBuilder<'_>, mir: &MirModule, f: &MirFunction, args: &[Value]) -> Vec<AotSpan> {
    let mut spans = Vec::new();
    for (p, &addr) in f.params.iter().zip(args).filter(|(p, _)| aot_by_pointer(p.mode, &p.ty)) {
        let edit = p.mode == ParamMode::Edit;
        let size = mir.size_of(&p.ty);
        if let MirType::Slice(elem) = &p.ty {
            // Validate the descriptor address before loading any of its words.
            spans.push(aot_fixed_span(b, addr, size, false));
            spans.push(aot_slice_span(b, addr, mir.size_of(elem), edit));
        } else {
            spans.push(aot_fixed_span(b, addr, size, edit));
            if p.ty == MirType::StrSlice {
                aot_check_string(b, addr);
            }
        }
    }
    if let (true, Some(&sret)) = (f.ret.is_aggregate(), args.get(f.params.len())) {
        spans.push(aot_fixed_span(b, sret, mir.size_of(&f.ret), true));
    }
    for (i, x) in spans.iter().enumerate() {
        for y in spans.iter().take(i).filter(|y| x.edit || y.edit) {
            aot_reject_overlap(b, x, y);
        }
    }
    spans
}

// @sace-calls mir_signature
// @sace-calls aot_guard_views
/// Define every guard declared by [`declare_aot`]: validate, then call the private body.
pub(super) fn define_aot_guards<M: ClifModule>(
    module: &mut M,
    mir: &MirModule,
    declared: &Declared,
    guards: &[(usize, FuncId)],
    ptr_ty: Type,
    frontend_config: TargetFrontendConfig,
) -> Result<(), JitError> {
    let mut ctx = module.make_context();
    let mut fn_ctx = FunctionBuilderContext::new();
    for &(idx, guard) in guards {
        let Some(f) = mir.functions.get(idx) else { continue };
        let Some(&body) = declared.func_ids.get(&f.name) else {
            return Err(JitError::FunctionNotFound(f.name.clone()));
        };
        ctx.func.signature = mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty);
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fn_ctx);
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
        module
            .define_function(guard, &mut ctx)
            .map_err(|e| JitError::Module(format!("define entry guard `{}`: {e:?}", f.name)))?;
        module.clear_context(&mut ctx);
    }
    Ok(())
}
