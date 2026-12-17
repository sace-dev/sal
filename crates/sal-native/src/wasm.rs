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
pub mod proofs;
mod str_lower;

use sal_mir::mir::{MirError, MirFunction, MirLinkage, MirModule, MirParam, MirType};
use decimal::rt_import_signature;
use encode::{CallTarget, ExportKind, FuncBody, FuncType, ImportFunc, RawFuncBody, encode_wasm_module, intern_func_type};
use es_bridge::{ExportRet, ExportSig};
pub use host::run_wasm_with_runtime;
use layout::RetShape;
use lower::lower_wasm_function;
use sal_core::ast::{Item, Module, Visibility};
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

/// Module-wide call targets and static `rodata` pool shared by every function lowering.
pub(crate) struct ModCtx<'m> {
    pub(crate) mir: &'m MirModule,
    pub(crate) fns: BTreeMap<String, FnDesc<'m>>,
    pub(crate) externs: BTreeMap<String, ExternDesc<'m>>,
    /// Defined index of the first frame helper (`entry::SP_GET`), right after the SAL functions.
    pub(crate) helper_base: u32,
    /// Deduplicated static read-only data pool for constant scalar array literals.
    pub(crate) rodata: rodata::RodataPool,
    /// Shadow-stack capacity in bytes (`(total_pages - rodata_pages) * 65_536`).
    pub(crate) mem_bytes: u32,
    /// First dynamic-heap byte (`align8(mem_bytes + rodata_len)`), used once a body calls a heap helper.
    pub(crate) heap_base: u32,
    pub(crate) proved: sal_mir::elide::ProvedNodes,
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

// @sace-calls heap_base
// @sace-calls func_type
// @sace-calls reserved
// @sace-calls collect_rodata
/// Call targets plus the interned function type index of every defined function.
fn build_ctx<'m>(mir: &'m MirModule, ordered: &[&'m MirFunction], types: &mut Vec<FuncType>, rodata: rodata::RodataPool, mem_bytes: u32, proved: sal_mir::elide::ProvedNodes) -> Result<(ModCtx<'m>, Vec<u32>), WasmError> {
    let helper_base = u32::try_from(ordered.len()).unwrap_or(u32::MAX);
    let heap_base = heap::heap_base(mem_bytes, u32::try_from(rodata.bytes.len()).unwrap_or(u32::MAX));
    let mut ctx = ModCtx { mir, fns: BTreeMap::new(), externs: BTreeMap::new(), helper_base, rodata, mem_bytes, heap_base, proved };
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
            let vty = layout::classify_param(ctx.mir, &f.name, &p.ty, p.mode)?;
            let ep = if p.ty == MirType::Bool && p.mode != sal_core::ast::ParamMode::Edit {
                es_bridge::ExportParam::Bool
            } else if vty == encode::ValType::I64 {
                es_bridge::ExportParam::I64
            } else {
                es_bridge::ExportParam::Num
            };
            params.push((p.name.as_str(), ep));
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
/// a [`MirLinkage::Export`] function is exported (never a synthesized helper, private, or non-entry function).
/// With `rodata` or a heap above the stack, writable host spans are confined below `stack_bytes`.
fn add_entry_code(ctx: &ModCtx<'_>, ordered: &[&MirFunction], types: &mut Vec<FuncType>, type_indices: &mut Vec<u32>, raw: &mut Vec<RawFuncBody>, heap_used: bool, scrub_heap: bool) -> Vec<u32> {
    for (type_idx, body) in entry::frame_helpers(types, ctx.helper_base, scrub_heap) {
        type_indices.push(type_idx);
        raw.push(body);
    }
    let has_rodata = !ctx.rodata.bytes.is_empty() || heap_used;
    let mut targets = Vec::with_capacity(ordered.len());
    for (idx, f) in (0u32..).zip(ordered) {
        let ret = ctx.fns.get(&f.name).map_or(RetShape::Void, |d| d.ret.clone());
        if f.linkage == MirLinkage::Internal || !entry::needs_entry_checks(f, &ret, has_rodata) {
            targets.push(idx);
            continue;
        }
        targets.push(u32::try_from(raw.len()).unwrap_or(u32::MAX));
        type_indices.push(type_indices.get(idx as usize).copied().unwrap_or_default());
        raw.push(entry::entry_wrapper(ctx.mir, f, idx, &ret, ctx.mem_bytes));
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

/// Compile a type-checked SAL [`Module`] to WebAssembly 1.0, optionally pruning to `entries`.
///
/// # Errors
/// Returns [`WasmError::Lower`] or [`WasmError::Module`] on lowering or link failure.
pub fn compile_module_wasm_for_entries(module: &Module, entries: Option<&[&str]>) -> Result<WasmArtifact, WasmError> {
    compile_module_wasm_for_entries_with_options(module, entries, WasmBuildOptions::default())
}

mod wide_arith;
mod es_views;
mod range;

// @sace-calls checked_i32_helpers
// @sace-calls float_math_helpers
/// Appends lazily-requested internal helpers (never exported in Section 7) and returns their
/// defined function indices by name.
fn add_internal_helpers(
    used: &BTreeSet<&'static str>,
    types: &mut Vec<FuncType>,
    type_indices: &mut Vec<u32>,
    raw: &mut Vec<RawFuncBody>,
    wipe_fn: u32,
) -> BTreeMap<&'static str, u32> {
    let mut indices = BTreeMap::new();
    let helpers = checked::checked_i32_helpers(used, types, wipe_fn).into_iter().chain(float_math::float_math_helpers(used, types));
    for (name, type_idx, body) in helpers {
        let idx = u32::try_from(raw.len()).unwrap_or(u32::MAX);
        type_indices.push(type_idx);
        raw.push(body);
        indices.insert(name, idx);
    }
    indices
}

/// Demotes `private function` declarations to [`MirLinkage::Internal`] unless `--entry`
/// explicitly selected export roots, so private helpers are never exported or ABI-wrapped.
fn demote_private_fns(mir: &mut MirModule, module: &Module, entries: Option<&[&str]>) {
    if entries.is_some() {
        return;
    }
    let private_fns: BTreeSet<String> = module
        .items
        .iter()
        .filter(|item| matches!(item, Item::Fn(_)) && item.visibility() == Visibility::Private)
        .map(Item::qualified_name)
        .collect();
    if private_fns.is_empty() {
        return;
    }
    for f in &mut mir.functions {
        if private_fns.contains(&f.name) {
            f.linkage = MirLinkage::Internal;
        }
    }
}

// @sace-calls demote_private_fns
// @sace-calls insert_scope_releases
/// Backend `SAL-MIR` passes: private demotion, then the native scope-exit releases of heap
/// handles (`String`, ...), which leave heap-free modules unchanged.
fn prepare_mir(mir: &mut MirModule, module: &Module, entries: Option<&[&str]>) {
    demote_private_fns(mir, module, entries);
    sal_mir::mir::own_pass::insert_scope_releases(mir);
    crate::plan::own_eq::short_circuit_own_eq(mir);
}

mod rodata;
mod heap;

pub use heap::compile_heap_probe_module;

/// Minimum allowed initial linear-memory size in 64 KiB WebAssembly pages.
pub const MIN_WASM_MEMORY_PAGES: u32 = 1;

/// Maximum allowed initial linear-memory size in 64 KiB WebAssembly pages (64 MiB).
pub const MAX_WASM_MEMORY_PAGES: u32 = 1024;

/// Size of one WebAssembly linear-memory page in bytes (64 KiB).
const WASM_PAGE_BYTES: u32 = 65_536;

/// Build options for compiling a SAL [`Module`] to WebAssembly 1.0.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WasmBuildOptions {
    /// Initial linear-memory size in 64 KiB WebAssembly pages (`1..=1024`; defaults to `1` + rodata pages).
    pub initial_memory_pages: Option<u32>,
    /// Size-focused build profile (`--size`).
    pub opt_size: bool,
    /// Release build profile (`--release`).
    pub release: bool,
    /// Signed proof facts (`sal prove --emit-facts`) for fail-closed check elision.
    pub proved_facts: Option<sal_mir::facts::ProvedFacts>,
    /// Also admit two-solver SMT facts (`--elide=smt`) for contract elision.
    pub elide_smt: bool,
}

/// Compile a type-checked SAL [`Module`] to a WebAssembly 1.0 binary with explicit [`WasmBuildOptions`].
///
/// # Errors
/// Returns [`WasmError::Lower`] or [`WasmError::Module`] on invalid options, lowering, or link failure.
pub fn compile_module_wasm_with_options(module: &Module, opts: WasmBuildOptions) -> Result<WasmArtifact, WasmError> {
    compile_module_wasm_for_entries_with_options(module, None, opts)
}

// @sace-calls lower_wasm_mir_with_proofs
// @sace-calls wasm_thin
// @sace-calls resolve_heap
// @sace-calls is_used
// @sace-calls globals
// @sace-calls memory_pages
// @sace-calls append
/// Compile a type-checked SAL [`Module`] to WebAssembly 1.0 with [`WasmBuildOptions`], optionally pruning to `entries`.
/// # Errors
/// Returns [`WasmError`] on invalid options, lowering, or link failure.
pub fn compile_module_wasm_for_entries_with_options(
    module: &Module,
    entries: Option<&[&str]>,
    opts: WasmBuildOptions,
) -> Result<WasmArtifact, WasmError> {
    let start = Instant::now();
    let _ = (opts.opt_size, opts.release);
    if let Some(p) = opts.initial_memory_pages
        && !(MIN_WASM_MEMORY_PAGES..=MAX_WASM_MEMORY_PAGES).contains(&p)
    {
        return Err(WasmError::Module(format!(
            "invalid WASM initial memory pages `{p}`: expected {MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}"
        )));
    }
    let (mut mir, mut proved) = proofs::lower_wasm_mir_with_proofs(module, entries, &opts)?;
    proofs::wasm_thin(&mut mir, &opts, &mut proved)?;
    let mut ordered: Vec<&MirFunction> = mir.functions.iter().collect();
    ordered.sort_by(|a, b| a.name.cmp(&b.name));
    let mut rodata = rodata::collect_rodata(&mir, &ordered);
    let rodata_len = u32::try_from(rodata.bytes.len()).unwrap_or(u32::MAX);
    let rodata_pages = rodata_len.div_ceil(WASM_PAGE_BYTES);
    let min_required_pages = MIN_WASM_MEMORY_PAGES.saturating_add(rodata_pages);
    let total_pages = match opts.initial_memory_pages {
        Some(p) if p < min_required_pages => {
            return Err(WasmError::Module(format!(
                "WASM initial memory pages `{p}` is less than minimum required `{min_required_pages}` page(s) (1 stack page + {rodata_pages} rodata page(s))"
            )));
        }
        Some(p) => p,
        None => min_required_pages,
    };
    let stack_bytes = (total_pages - rodata_pages).saturating_mul(WASM_PAGE_BYTES);
    if stack_bytes.checked_add(rodata_len).is_none_or(|end| end > i32::MAX.cast_unsigned()) {
        return Err(WasmError::Module(format!(
            "WASM static memory layout ({stack_bytes} stack bytes + {rodata_len} rodata bytes) exceeds signed i32 address space"
        )));
    }
    rodata.base = stack_bytes;
    layout::validate_layouts(&mir, stack_bytes)?;
    let mut types: Vec<FuncType> = Vec::new();
    let (ctx, mut func_type_indices) = build_ctx(&mir, &ordered, &mut types, rodata, stack_bytes, proved)?;
    let lowered_wasm = sal_core::parallel::par_map(&ordered, 32, |&f| {
        let ret = ctx.fns.get(&f.name).map_or(RetShape::Void, |d| d.ret.clone());
        lower_wasm_function(&ctx, f, ret)
    });
    let mut raw_bodies: Vec<RawFuncBody> = Vec::with_capacity(ordered.len());
    let mut used_imports: BTreeSet<String> = BTreeSet::new();
    let mut used_internal: BTreeSet<&'static str> = BTreeSet::new();
    for res in lowered_wasm {
        let (raw_body, fn_imports) = res?;
        used_imports.extend(fn_imports);
        used_internal.extend(raw_body.code.internal_calls());
        raw_bodies.push(raw_body);
    }
    let heap_env = heap::HeapEnv { heap_base: ctx.heap_base, max_pages: MAX_WASM_MEMORY_PAGES, wipe_fn: ctx.helper_base + entry::TRAP_WIPE, live_tags: 0 };
    let (heap_reg, str_exports) = heap::heap_str::resolve_heap(ctx.mir, &ordered, &mut used_internal, heap_env);
    let (heap_used, heap_globals, mem_pages) = (heap_reg.is_used(), heap_reg.globals(), heap_reg.memory_pages(total_pages)?);
    let targets = add_entry_code(&ctx, &ordered, &mut types, &mut func_type_indices, &mut raw_bodies, heap_used, heap_reg.scrubs_secrets());
    let mut internal_indices = add_internal_helpers(&used_internal, &mut types, &mut func_type_indices, &mut raw_bodies, ctx.helper_base + entry::TRAP_WIPE);
    heap_reg.append(&mut types, &mut func_type_indices, &mut raw_bodies, &mut internal_indices);
    let (imports, import_indices) = resolve_imports(&ctx, &used_imports, &mut types)?;
    let import_count = u32::try_from(imports.len()).unwrap_or(u32::MAX);
    let resolved_bodies = sal_core::parallel::par_map(&raw_bodies, 32, |raw| {
        let code = raw.code.resolve_calls(|target| match target {
            CallTarget::Defined(d) => Ok(import_count + d),
            CallTarget::Import(name) => import_indices
                .get(name)
                .copied()
                .ok_or_else(|| WasmError::Module(format!("unresolved WASM import `{name}`"))),
            CallTarget::Internal(name) => internal_indices
                .get(name)
                .copied()
                .map(|d| import_count + d)
                .ok_or_else(|| WasmError::Module(format!("unresolved WASM internal helper `{name}`"))),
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
    wasm_exports.extend(str_exports.iter().filter_map(|n| internal_indices.get(n).map(|d| (*n, ExportKind::Func, import_count + d))));
    let bytes = encode_wasm_module(&types, &imports, &func_type_indices, &wasm_exports, &bodies, &ctx.rodata.bytes, mem_pages, stack_bytes, &heap_globals);
    // Host views must also stay out of the heap, which may grow up to the end of memory.
    let rodata_span = (!ctx.rodata.bytes.is_empty() || heap_used).then(|| {
        let len = u32::try_from(ctx.rodata.bytes.len()).unwrap_or(u32::MAX);
        (ctx.rodata.base, if heap_used { u32::MAX } else { ctx.rodata.base.saturating_add(len) })
    });
    let js_loader = es_bridge::render_es_bridge(&export_sigs(&ctx, &exported)?, ctx.mir, &exported, !imports.is_empty(), rodata_span);
    let exports = exported.iter().map(|f| f.name.clone()).collect();
    Ok(WasmArtifact { bytes, js_loader, compile_micros: start.elapsed().as_micros(), exports })
}

mod own_lower;
mod float_math;
