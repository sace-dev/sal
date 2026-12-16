#![forbid(unsafe_code)]
//! Zero-dependency, pure-Rust WebAssembly 1.0 binary emitter for SAL, lowered from `SAL-MIR`
//! ([`sal_mir::mir::lower_module_to_mir`]): contracts, `old(...)`, `if` / `match` expressions and
//! structural `assertEq` arrive as explicit MIR statements, so this backend only maps typed MIR
//! onto wasm locals, a 64 KiB linear-memory shadow stack, and `"env"` `Decimal128` host imports.

mod agg;
mod arrays;
mod bits;
mod checked;
mod decimal;
mod encode;
mod entry;
mod es_bridge;
mod expr;
mod host;
mod layout;
mod lower;
mod lower_ctrl;
mod numeric;
mod p112;

use sal_mir::mir::{MirError, MirFunction, MirLinkage, MirModule, MirParam, MirType};
use decimal::rt_import_signature;
use encode::{CallTarget, ExportKind, FuncBody, FuncType, ImportFunc, RawFuncBody, encode_wasm_module, intern_func_type};
use es_bridge::{ExportRet, ExportSig};
pub use host::run_wasm_with_runtime;
use layout::RetShape;
use lower::lower_wasm_function;
use sal_core::ast::Module;
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;
use thiserror::Error;

/// Errors produced when emitting or executing a WebAssembly 1.0 binary from a SAL module.
#[derive(Debug, Error)]
pub enum WasmError {
    #[error("WASM lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("WASM runtime trap in `{function}`: {message}")]
    Trap { function: String, message: String },
    #[error("WASM module error: {0}")]
    Module(String),
}

/// Compiled WebAssembly 1.0 binary module and ES2022 host loader.
#[derive(Debug, Clone)]
pub struct WasmArtifact {
    pub bytes: Vec<u8>,
    pub js_loader: String,
    pub compile_micros: u128,
    pub exports: Vec<String>,
}

/// A defined (exported) SAL function: its wasm function index among the definitions.
pub(crate) struct FnDesc<'m> {
    pub(crate) idx: u32,
    pub(crate) params: &'m [MirParam],
    pub(crate) ret: RetShape,
    pub(crate) ret_ty: &'m MirType,
}

/// An `extern` imported from `"env"` under its bare symbol.
pub(crate) struct ExternDesc<'m> {
    pub(crate) params: &'m [MirParam],
    pub(crate) ret: RetShape,
    pub(crate) ret_ty: &'m MirType,
    pub(crate) func_type: FuncType,
}

/// Module-wide call targets shared by every function lowering.
pub(crate) struct ModCtx<'m> {
    pub(crate) mir: &'m MirModule,
    pub(crate) fns: BTreeMap<String, FnDesc<'m>>,
    pub(crate) externs: BTreeMap<String, ExternDesc<'m>>,
    /// Defined index of the first frame helper (`entry::SP_GET`), right after the SAL functions.
    pub(crate) helper_base: u32,
}

// @sace-calls mir_error_parts
fn mir_error(e: MirError) -> WasmError {
    match crate::plan::mir_error_parts(e, "<layout>") {
        Ok((function, message)) => WasmError::Lower { function, message },
        Err(name) => WasmError::Module(format!("entry function `{name}` not found")),
    }
}

/// Internal export reading the shadow-stack pointer `$sp` (the ES loader saves it per call).
const SP_GET_EXPORT: &str = "__sal_sp_get";

/// Internal export restoring `$sp` after a trap unwound nested SAL frames (WebAssembly 1.0
/// cannot export a mutable global).
const SP_SET_EXPORT: &str = "__sal_sp_set";

fn reserved(function: &str, message: String) -> WasmError {
    WasmError::Lower { function: function.to_string(), message }
}

// @sace-calls func_type
// @sace-calls reserved
/// Call targets plus the interned function type index of every defined function.
fn build_ctx<'m>(mir: &'m MirModule, ordered: &[&'m MirFunction], types: &mut Vec<FuncType>) -> Result<(ModCtx<'m>, Vec<u32>), WasmError> {
    let helper_base = u32::try_from(ordered.len()).unwrap_or(u32::MAX);
    let mut ctx = ModCtx { mir, fns: BTreeMap::new(), externs: BTreeMap::new(), helper_base };
    for ext in &mir.externs {
        // Externs WebAssembly 1.0 cannot express stay unbound (calling one fails closed).
        if let Ok((func_type, ret)) = layout::func_type(mir, &ext.name, &ext.params, &ext.ret, true) {
            ctx.externs.insert(ext.name.clone(), ExternDesc { params: &ext.params, ret, ret_ty: &ext.ret, func_type });
        }
    }
    let mut type_indices = Vec::with_capacity(ordered.len());
    let mut seen: BTreeSet<&str> = BTreeSet::from(["memory", SP_GET_EXPORT, SP_SET_EXPORT]);
    for (idx, f) in (0u32..).zip(ordered) {
        let name = f.name.as_str();
        let export = f.linkage == MirLinkage::Export;
        if export && name == "memory" {
            return Err(reserved(name, "WASM export name `memory` is reserved for linear memory".to_string()));
        }
        if export && !seen.insert(name) {
            return Err(reserved(name, format!("duplicate WASM export name `{name}`")));
        }
        let (ft, ret) = layout::func_type(mir, name, &f.params, &f.ret, false)?;
        type_indices.push(intern_func_type(types, ft));
        ctx.fns.insert(f.name.clone(), FnDesc { idx, params: &f.params, ret, ret_ty: &f.ret });
    }
    Ok((ctx, type_indices))
}

// @sace-calls rt_import_signature
/// `"env"` imports in symbol order: their entries and the symbol → function index map.
fn resolve_imports(ctx: &ModCtx<'_>, used: &BTreeSet<String>, types: &mut Vec<FuncType>) -> Result<(Vec<ImportFunc>, BTreeMap<String, u32>), WasmError> {
    let mut imports: Vec<ImportFunc> = Vec::with_capacity(used.len());
    let mut indices: BTreeMap<String, u32> = BTreeMap::new();
    for (idx, sym) in (0u32..).zip(used) {
        let ft = rt_import_signature(sym)
            .or_else(|| ctx.externs.get(sym).map(|e| e.func_type.clone()))
            .ok_or_else(|| WasmError::Module(format!("unknown WASM import `{sym}`")))?;
        let type_idx = intern_func_type(types, ft);
        indices.insert(sym.clone(), idx);
        // Namespaced externs import their bare symbol, matching the JIT / AOT / LLVM linkers.
        let name = sal_mir::mir::extern_symbol(sym).to_string();
        imports.push(ImportFunc { module: "env", name, type_idx });
    }
    Ok((imports, indices))
}

/// How the loader converts the result of `f` (unsigned / `Bool` scalars, `sret` buffers).
fn export_ret(mir: &MirModule, f: &MirFunction, shape: Option<&RetShape>) -> ExportRet {
    use sal_core::numeric::IntWidth;
    match (shape, &f.ret) {
        (Some(RetShape::Sret), MirType::Int(IntWidth::Int128)) => ExportRet::Wide { signed: true },
        (Some(RetShape::Sret), MirType::Int(IntWidth::UInt128)) => ExportRet::Wide { signed: false },
        (Some(RetShape::Sret), ty) => ExportRet::Sret(mir.size_of(ty)),
        (_, MirType::Int(IntWidth::UInt64)) => ExportRet::U64,
        (_, MirType::Int(IntWidth::UInt32)) => ExportRet::U32,
        (_, MirType::Bool) => ExportRet::Bool,
        _ => ExportRet::Plain,
    }
}

// @sace-calls export_ret
/// Loader signatures of the exported functions.
fn export_sigs<'m>(ctx: &ModCtx<'m>, ordered: &[&'m MirFunction]) -> Result<Vec<ExportSig<'m>>, WasmError> {
    let mut sigs = Vec::with_capacity(ordered.len());
    for f in ordered {
        let mut params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            params.push((p.name.as_str(), layout::classify_param(ctx.mir, &f.name, &p.ty, p.mode)?));
        }
        let ret = export_ret(ctx.mir, f, ctx.fns.get(&f.name).map(|d| &d.ret));
        sigs.push(ExportSig { name: f.name.as_str(), params, ret });
    }
    Ok(sigs)
}

// @sace-calls frame_helpers
// @sace-calls needs_entry_checks
// @sace-calls entry_wrapper
/// Appends the frame helpers and one checked wrapper per hostile-view export (LLVM's
/// `slice_entry` rule) after the SAL bodies; returns the defined index each export binds to. Only
/// a [`MirLinkage::Export`] function is exported (never a synthesized helper or non-entry function).
fn add_entry_code(ctx: &ModCtx<'_>, ordered: &[&MirFunction], types: &mut Vec<FuncType>, type_indices: &mut Vec<u32>, raw: &mut Vec<RawFuncBody>) -> Vec<u32> {
    for (type_idx, body) in entry::frame_helpers(types, ctx.helper_base) {
        type_indices.push(type_idx);
        raw.push(body);
    }
    let mut targets = Vec::with_capacity(ordered.len());
    for (idx, f) in (0u32..).zip(ordered) {
        let ret = ctx.fns.get(&f.name).map_or(RetShape::Void, |d| d.ret.clone());
        if f.linkage == MirLinkage::Internal || !entry::needs_entry_checks(f, &ret) {
            targets.push(idx);
            continue;
        }
        targets.push(u32::try_from(raw.len()).unwrap_or(u32::MAX));
        type_indices.push(type_indices.get(idx as usize).copied().unwrap_or_default());
        raw.push(entry::entry_wrapper(ctx.mir, f, idx, &ret));
    }
    targets
}

// @sace-calls compile_module_wasm_for_entries
/// Compile a type-checked SAL [`Module`] to a WebAssembly 1.0 binary through `SAL-MIR`.
///
/// # Errors
/// Returns [`WasmError::Lower`] or [`WasmError::Module`] on lowering or link failure.
pub fn compile_module_wasm(module: &Module) -> Result<WasmArtifact, WasmError> {
    compile_module_wasm_for_entries(module, None)
}

mod wide;

// @sace-calls lower_module_to_mir
// @sace-calls mir_error
// @sace-calls validate_layouts
// @sace-calls build_ctx
// @sace-calls lower_wasm_function
// @sace-calls resolve_imports
// @sace-calls export_sigs
// @sace-calls render_es_bridge
// @sace-calls add_entry_code
/// Compile a type-checked SAL [`Module`] to WebAssembly 1.0, optionally pruning to `entries`.
///
/// # Errors
/// Returns [`WasmError::Lower`] or [`WasmError::Module`] on lowering or link failure.
pub fn compile_module_wasm_for_entries(module: &Module, entries: Option<&[&str]>) -> Result<WasmArtifact, WasmError> {
    let start = Instant::now();
    // `Secret<T>` lowers to `T`; each scrub `Drop` zeroes its linear-memory bytes or fails closed.
    let mir = sal_mir::mir::lower_module_to_mir(module, entries).map_err(mir_error)?;
    layout::validate_layouts(&mir)?;
    let mut ordered: Vec<&MirFunction> = mir.functions.iter().collect();
    ordered.sort_by(|a, b| a.name.cmp(&b.name));
    let mut types: Vec<FuncType> = Vec::new();
    let (ctx, mut func_type_indices) = build_ctx(&mir, &ordered, &mut types)?;
    let lowered_wasm = sal_core::parallel::par_map(&ordered, 32, |&f| {
        let ret = ctx.fns.get(&f.name).map_or(RetShape::Void, |d| d.ret.clone());
        lower_wasm_function(&ctx, f, ret)
    });
    let mut raw_bodies: Vec<RawFuncBody> = Vec::with_capacity(ordered.len());
    let mut used_imports: BTreeSet<String> = BTreeSet::new();
    for res in lowered_wasm {
        let (raw_body, fn_imports) = res?;
        used_imports.extend(fn_imports);
        raw_bodies.push(raw_body);
    }
    let targets = add_entry_code(&ctx, &ordered, &mut types, &mut func_type_indices, &mut raw_bodies);
    let (imports, import_indices) = resolve_imports(&ctx, &used_imports, &mut types)?;
    let import_count = u32::try_from(imports.len()).unwrap_or(u32::MAX);
    let resolved_bodies = sal_core::parallel::par_map(&raw_bodies, 32, |raw| {
        let code = raw.code.resolve_calls(|target| match target {
            CallTarget::Defined(d) => Ok(import_count + d),
            CallTarget::Import(name) => import_indices
                .get(name)
                .copied()
                .ok_or_else(|| WasmError::Module(format!("unresolved WASM import `{name}`"))),
        })?;
        Ok::<FuncBody, WasmError>(FuncBody { locals: raw.locals.clone(), code })
    });
    let mut bodies: Vec<FuncBody> = Vec::with_capacity(resolved_bodies.len());
    for res in resolved_bodies {
        bodies.push(res?);
    }
    let mut wasm_exports: Vec<(&str, ExportKind, u32)> = vec![("memory", ExportKind::Memory, 0)];
    let exported: Vec<&MirFunction> = ordered.iter().copied().filter(|f| f.linkage == MirLinkage::Export).collect();
    for (f, target) in ordered.iter().zip(targets).filter(|(f, _)| f.linkage == MirLinkage::Export) {
        wasm_exports.push((f.name.as_str(), ExportKind::Func, import_count + target));
    }
    for (name, helper) in [(SP_GET_EXPORT, entry::SP_GET), (SP_SET_EXPORT, entry::SP_SET)] {
        wasm_exports.push((name, ExportKind::Func, import_count + ctx.helper_base + helper));
    }
    let bytes = encode_wasm_module(&types, &imports, &func_type_indices, &wasm_exports, &bodies);
    let js_loader = es_bridge::render_es_bridge(&export_sigs(&ctx, &exported)?, !imports.is_empty());
    let exports = exported.iter().map(|f| f.name.clone()).collect();
    Ok(WasmArtifact { bytes, js_loader, compile_micros: start.elapsed().as_micros(), exports })
}

mod wide_arith;
