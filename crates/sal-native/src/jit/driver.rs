//! Module-level `SAL-MIR` -> Cranelift driver shared by the in-process JIT and the AOT object
//! backend: C-ABI signatures, symbol declaration, and per-function definition.
//!
//! ABI (identical to the LLVM backend and `libsal_rt.a`): scalars pass in their exact
//! Cranelift width (`Bool`, handles and `Decimal128` handles are `i64`); `edit` parameters
//! and every aggregate pass by address; an aggregate result is written through a trailing
//! `sret` pointer and the call returns `i64 0`; an `extern` returning `Unit` returns nothing.
//! SAL functions are defined under [`mangle_symbol`] names, externs import their bare C name.

mod parallel;

use super::JitError;
use super::builtins::BuiltinCache;
use super::lower::{LowerEnv, lower_function};
use sal_mir::mir::ffi_abi::is_foreign_extern;
use sal_mir::mir::{MirModule, MirParam, MirType, ScalarRepr, extern_symbol, mangle_symbol};
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{AbiParam, Function, Signature, Type, UserFuncName, types};
use cranelift_codegen::isa::{TargetFrontendConfig, TargetIsa};
use cranelift_frontend::FunctionBuilderContext;
use cranelift_module::{FuncId, Linkage, Module as ClifModule, ModuleReloc};
use sal_core::ast::ParamMode;
use std::collections::BTreeMap;

/// Target trap and literal-linkage policy shared across Cranelift JIT and AOT lowering.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClifTargetMode {
    Jit,
    Aot,
}

impl ClifTargetMode {
    #[must_use]
    pub const fn data_linkage(self) -> Linkage {
        match self {
            Self::Jit => Linkage::Preemptible,
            Self::Aot => Linkage::Local,
        }
    }
}

/// Cranelift type of a scalar storage class.
#[must_use]
pub(crate) const fn repr_type(repr: ScalarRepr) -> Type {
    match repr {
        ScalarRepr::I8 => types::I8,
        ScalarRepr::I16 => types::I16,
        ScalarRepr::I32 => types::I32,
        ScalarRepr::I64 => types::I64,
        ScalarRepr::I128 => types::I128,
        ScalarRepr::F32 => types::F32,
        ScalarRepr::F64 => types::F64,
    }
}

// @sace-calls repr_type
/// Cranelift type of a scalar `MirType` (`i64` for aggregates, which callers pass by address).
#[must_use]
pub(crate) fn scalar_type(ty: &MirType) -> Type {
    ty.scalar_repr().map_or(types::I64, repr_type)
}

// @sace-calls repr_type
/// ABI type of a value of `ty`: its scalar type, or `ptr_ty` for an aggregate.
#[must_use]
pub(crate) fn abi_type(ty: &MirType, ptr_ty: Type) -> Type {
    ty.scalar_repr().map_or(ptr_ty, repr_type)
}

// @sace-calls abi_type
/// Fill `sig` with the C ABI of a SAL function or `extern`.
pub(crate) fn mir_signature(mut sig: Signature, params: &[MirParam], ret: &MirType, is_extern: bool, ptr_ty: Type) -> Signature {
    for p in params {
        let ty = if p.mode == ParamMode::Edit { ptr_ty } else { abi_type(&p.ty, ptr_ty) };
        sig.params.push(AbiParam::new(ty));
    }
    if ret.is_aggregate() {
        sig.params.push(AbiParam::new(ptr_ty));
        sig.returns.push(AbiParam::new(types::I64));
    } else if !(is_extern && *ret == MirType::Unit) {
        sig.returns.push(AbiParam::new(abi_type(ret, ptr_ty)));
    }
    sig
}

/// Declared Cranelift ids of every function and extern of a `SAL-MIR` module.
pub(crate) struct Declared {
    /// MIR name (qualified `a::b::f` or extern name) -> Cranelift function id.
    pub func_ids: BTreeMap<String, FuncId>,
    /// Exported (defined) native symbols, in declaration order.
    pub exports: Vec<String>,
}

// @sace-calls mir_signature
// @sace-calls extern_symbol
// @sace-calls mangle_symbol
// @sace-calls clif_ffi_signature
// @sace-calls is_foreign_extern
/// Import every extern (rejected unless `extern_ok(symbol)`) and declare every function.
pub(crate) fn declare_mir<M: ClifModule>(
    module: &mut M,
    mir: &MirModule,
    ptr_ty: Type,
    extern_ok: impl Fn(&str) -> bool,
) -> Result<Declared, JitError> {
    let mut func_ids = BTreeMap::new();
    for ext in &mir.externs {
        let symbol = extern_symbol(&ext.name);
        if !extern_ok(symbol) {
            return Err(JitError::Module(format!(
                "unresolved extern function `{}` (not registered in JIT runtime)",
                ext.name
            )));
        }
        let sig = if is_foreign_extern(&ext.name) {
            super::ffi_call::clif_ffi_signature(module.make_signature(), mir, ext, ptr_ty)
        } else {
            mir_signature(module.make_signature(), &ext.params, &ext.ret, true, ptr_ty)
        };
        let id = module
            .declare_function(symbol, Linkage::Import, &sig)
            .map_err(|e| JitError::Module(format!("import `{}`: {e}", ext.name)))?;
        func_ids.insert(ext.name.clone(), id);
    }
    let mut exports = Vec::with_capacity(mir.functions.len());
    for f in &mir.functions {
        let sig = mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty);
        let symbol = mangle_symbol(&f.name);
        let id = module
            .declare_function(&symbol, Linkage::Export, &sig)
            .map_err(|e| JitError::Module(format!("declare `{}`: {e}", f.name)))?;
        func_ids.insert(f.name.clone(), id);
        exports.push(symbol);
    }
    Ok(Declared { func_ids, exports })
}

/// Compiled machine code and relocations for one Cranelift function.
struct CompiledFn {
    id: FuncId,
    name: String,
    alignment: u64,
    bytes: Vec<u8>,
    relocs: Vec<ModuleReloc>,
}

/// Compile one chunk of Cranelift functions on a worker thread (deterministic order preserved).
fn compile_chunk(
    isa: &dyn TargetIsa,
    chunk: Vec<(FuncId, String, Function)>,
) -> Result<Vec<CompiledFn>, JitError> {
    let mut ctx = cranelift_codegen::Context::new();
    let mut ctrl = ControlPlane::default();
    let mut out = Vec::with_capacity(chunk.len());
    for (id, name, func) in chunk {
        ctx.func = func;
        let _ = ctx
            .compile(isa, &mut ctrl)
            .map_err(|e| JitError::Module(format!("compile `{name}`: {e:?}")))?;
        let Some(compiled) = ctx.compiled_code() else {
            return Err(JitError::Module(format!("compile `{name}`: missing compiled code")));
        };
        let alignment = u64::from(compiled.buffer.alignment);
        let bytes = compiled.buffer.data().to_vec();
        let relocs = compiled
            .buffer
            .relocs()
            .iter()
            .map(|r| ModuleReloc::from_mach_reloc(r, &ctx.func, id))
            .collect();
        ctx.clear();
        out.push(CompiledFn { id, name, alignment, bytes, relocs });
    }
    Ok(out)
}

// @sace-calls compile_chunk
/// Compile `(id, name, func)` items — serially for small modules and in parallel across OS
/// threads for larger batches — then define each compiled body into `module` in source order.
pub(crate) fn compile_and_define_functions<M: ClifModule>(
    module: &mut M,
    items: Vec<(FuncId, String, Function)>,
) -> Result<(), JitError> {
    if items.len() < 8 {
        let mut ctx = module.make_context();
        for (id, name, func) in items {
            ctx.func = func;
            module
                .define_function(id, &mut ctx)
                .map_err(|e| JitError::Module(format!("define `{name}`: {e:?}")))?;
            module.clear_context(&mut ctx);
        }
        return Ok(());
    }
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .min(items.len().div_ceil(4))
        .max(1);
    let chunk_size = items.len().div_ceil(workers);
    let compiled_chunks: Vec<Result<Vec<CompiledFn>, JitError>> = {
        let isa = module.isa();
        let mut iter = items.into_iter();
        let mut chunks = Vec::with_capacity(workers);
        loop {
            let chunk: Vec<_> = iter.by_ref().take(chunk_size).collect();
            if chunk.is_empty() {
                break;
            }
            chunks.push(chunk);
        }
        std::thread::scope(|scope| {
            let handles: Vec<_> = chunks
                .into_iter()
                .map(|chunk| scope.spawn(move || compile_chunk(isa, chunk)))
                .collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join().unwrap_or_else(|_| {
                        Err(JitError::Module("Cranelift worker thread panicked".to_string()))
                    })
                })
                .collect()
        })
    };
    for chunk in compiled_chunks {
        for item in chunk? {
            module
                .define_function_bytes(item.id, item.alignment, &item.bytes, &item.relocs)
                .map_err(|e| JitError::Module(format!("define `{}`: {e:?}", item.name)))?;
        }
    }
    Ok(())
}

// @sace-calls data_linkage
// @sace-calls define_mir_aot_parallel
// @sace-calls mir_signature
// @sace-calls lower_function
// @sace-calls mir_recursive_fns
// @sace-calls compile_and_define_functions
/// Lower and define every function of `mir` (declared by [`declare_mir`]) in `module`, with
/// no runtime check at the `proved` nodes of `mir` (`--proofs`, see `super::proofs`) and, for
/// the JIT with `sites`, located traps (see `super::trap_sites`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn define_mir<M: ClifModule>(
    module: &mut M,
    mir: &MirModule,
    proved: &sal_mir::elide::ProvedNodes,
    declared: &Declared,
    ptr_ty: Type,
    frontend_config: TargetFrontendConfig,
    mode: ClifTargetMode,
    sites: Option<&super::trap_sites::JitSiteTable>,
) -> Result<(), JitError> {
    let callables = crate::plan::linkage::CallableIndex::new(mir);
    let recursive = crate::plan::linkage::mir_recursive_fns(mir);
    let env = LowerEnv { mir, callables: &callables, func_ids: &declared.func_ids, ptr_ty, frontend_config, mode, recursive: &recursive, proved, sites };
    if mode == ClifTargetMode::Aot
        && parallel::define_mir_aot_parallel(module, mir, declared, &env, ptr_ty)?
    {
        return Ok(());
    }
    let mut cache = BuiltinCache::new(mode.data_linkage());
    let mut fn_ctx = FunctionBuilderContext::new();
    let mut lowered = Vec::with_capacity(mir.functions.len());
    for f in &mir.functions {
        let Some(&id) = declared.func_ids.get(&f.name) else {
            return Err(JitError::FunctionNotFound(f.name.clone()));
        };
        let mut func = Function::with_name_signature(
            UserFuncName::user(0, id.as_u32()),
            mir_signature(module.make_signature(), &f.params, &f.ret, false, ptr_ty),
        );
        lower_function(&mut func, &mut fn_ctx, module, &env, &mut cache, f)?;
        lowered.push((id, f.name.clone(), func));
    }
    compile_and_define_functions(module, lowered)
}

// @sace-calls apply_direct_ownership
// @sace-calls insert_scope_releases
// @sace-calls verify_mir_native
/// Native-only `SAL 1.1.4` step run on verified `SAL-MIR` by the Cranelift JIT, the Cranelift
/// AOT object backend and the LLVM backend (never by a source emitter): lower provably
/// `Exclusive` container mutations / drops to their `*_unique` / `*_drop_direct` runtime twins,
/// then release compiler-owned handles at scope exits (`sal_rt_handle_release`), and verify
/// the result again (`verify_mir_native`: types, scopes and secret exit paths included); then
/// give reflexive `Own<T>` `==` helpers their same-box fast path (`plan::own_eq`).
// @sace-calls short_circuit_own_eq
pub(crate) fn native_mir(mut mir: MirModule) -> Result<MirModule, sal_mir::mir::MirError> {
    sal_mir::mir::own_pass::apply_direct_ownership(&mut mir)?;
    sal_mir::mir::own_pass::insert_scope_releases(&mut mir);
    sal_mir::mir::verify_mir_native(&mir)?;
    crate::plan::own_eq::short_circuit_own_eq(&mut mir);
    Ok(mir)
}

// @sace-calls mir_error_parts
/// Map a `SAL-MIR` lowering / verification error onto the JIT error space.
#[must_use]
pub(crate) fn mir_error(e: sal_mir::mir::MirError) -> JitError {
    match crate::plan::mir_error_parts(e, "<module>") {
        Ok((function, message)) => JitError::Lower { function, message },
        Err(name) => JitError::FunctionNotFound(name),
    }
}
