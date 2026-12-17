#![forbid(unsafe_code)]
//! Typed LLVM IR (`.ll`) release (`-O3`) and size (`-Oz`) native backend driven by `SAL-MIR`.
//!
//! `sal` links no C++ `libLLVM`: this module emits plain LLVM IR text which an external
//! `clang` compiles into a relocatable object that is ABI-compatible with the Cranelift AOT
//! backend (same naturally aligned `SAL-MIR` aggregate layouts, aggregates by pointer,
//! trailing `sret` pointer, `Bool` as an `i64` value stored in one byte; exported `Bool`
//! parameters and extern `Bool` results are canonicalized to 0 / 1). MVS provenance is encoded as `noalias` / `readonly` /
//! `nocapture` / `nonnull` / `dereferenceable` parameter attributes, checked arithmetic
//! lowers to `llvm.*.with.overflow.*` intrinsics, and every trap branches to one shared
//! `cold noreturn` `@.sal.trap(i32 code)` stub that calls `abort()`. Namespaced functions are
//! defined under their bijective plain-ASCII `sal_ns_...` symbol (see [`sal_mir::mir::mangle_symbol`]);
//! top-level names are unchanged, except reserved C symbols (see [`linkage`]). `Own<T>` boxes,
//! typed containers and `Slice` / `StrSlice` views run on the `sal_rt_*` runtime with no
//! heap allocation for views.
//!
//! Only `internal` helpers (never exported, never address-taken: `SAL-MIR` has no function
//! pointers, closures are defunctionalized into direct calls) may return a small plain
//! record / choice (1..=16 bytes, no `Decimal` / `Own` / view) as an SSA value instead of
//! through `sret` (a typed lane struct such as `{ i8, i32 }`, see `small_ret`); exported
//! functions keep the C ABI above.

mod array;
mod bitwise;
mod checked;
mod compile;
mod container_words;
mod control;
mod debug;
mod expr;
mod ffi_call;
mod func;
pub(crate) mod inline;
mod linkage;
mod own;
mod proof_seam;
mod range;
mod range_field;
mod range_loop;
mod range_refine;
mod range_visit;
mod small_ret;
mod view;

pub use compile::{compile_mir_llvm_object, find_clang};
pub use sal_mir::elide;
use debug::{ll_finish_module, ll_lower};
use sal_mir::mir::{EntryExports, MirError, MirLinkage, MirModule, MirParam, MirType, ScalarRepr, extern_symbol, lower_module_to_mir, mangle_symbol};
use sal_core::{ast::{Module, ParamMode}, numeric::IntWidth};
use std::{collections::BTreeMap, fmt::Write as _};
use thiserror::Error;

/// Errors raised while emitting or compiling LLVM IR.
#[derive(Debug, Error)]
pub enum LlvmError {
    #[error(transparent)]
    Mir(#[from] MirError),
    #[error("LLVM IR emission error in `{function}`: {message}")]
    Emit { function: String, message: String },
    #[error("no `clang` found to compile LLVM IR (set `SAL_CLANG` or put `clang` on PATH)")]
    ClangNotFound,
    #[error("LLVM toolchain error: {0}")]
    Tool(String),
    #[error("I/O error during LLVM build: {0}")]
    Io(String),
}

/// Optimization pipeline used to compile the emitted IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum LlvmOptLevel {
    /// `sal build --release`: `clang -O3`.
    #[default]
    O3,
    /// `sal build --release --size`: `clang -Oz -ffunction-sections -fdata-sections`.
    Oz,
}

impl LlvmOptLevel {
    #[must_use]
    pub const fn clang_flag(self) -> &'static str {
        match self {
            Self::O3 => "-O3",
            Self::Oz => "-Oz",
        }
    }
}

/// Options for [`compile_module_llvm_object`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LlvmBuildOptions {
    pub opt: LlvmOptLevel,
    /// `--entry` roots for reachable-symbol tree-shaking (`None` keeps every function).
    pub entries: Option<Vec<String>>,
    /// `sal prove --emit-facts` output: proved contract clauses are not checked at runtime
    /// (see [`elide`]).
    pub proved_facts: Option<sal_mir::facts::ProvedFacts>,
    /// Also elide on two-solver SMT facts (`--elide=smt`), not only certified ones.
    pub elide_smt: bool,
    /// `-g`: DWARF v5 metadata and located trap messages (source files of the projection).
    pub debug: Option<sal_mir::debug_map::DebugSources>,
}

/// A native relocatable object compiled from `SAL-MIR` through LLVM.
#[derive(Debug, Clone)]
pub struct LlvmArtifact {
    pub object_bytes: Vec<u8>,
    pub ir: String,
    pub target_triple: String,
    pub compile_micros: u128,
    pub exports: Vec<String>,
    pub opt: LlvmOptLevel,
}

impl LlvmArtifact {
    /// `true` if the object references any `sal_rt_*` runtime symbol (link `libsal_rt.a`).
    #[must_use]
    pub fn needs_sal_runtime(&self) -> bool {
        crate::aot::object_bytes_need_sal_runtime(&self.object_bytes)
    }
}

/// Lower a checked module to native `SAL-MIR` (tree-shaken to `entries`) and emit LLVM IR text
/// before any release thinning (see [`emit_module_llvm_ir_with`]).
pub fn emit_module_llvm_ir(module: &Module, entries: Option<&[&str]>) -> Result<String, LlvmError> {
    let module = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Native);
    let mir = lower_module_to_mir(&module, entries).and_then(crate::jit::driver::native_mir)?;
    emit_mir_llvm_ir_for_entries(&mir, LlvmOptLevel::O3, entries)
}

/// Native `SAL-MIR`, certified nodes, one line per certified fn, and `-g` state (of the module lowered).
type Lowered = (MirModule, elide::ProofLink, Option<debug::LlDebug>);

// @sace-calls elide_proved_for_target
// @sace-calls ll_link_proved
// @sace-calls ll_lower
// @sace-calls ll_specialize
// @sace-calls ll_thin
/// Native `SAL-MIR` of `module` (direct ownership first: certified nodes are keyed by address; the
/// `requires`-free clones keep `CoW`), clauses `options.proved_facts` prove dropped, certified calls
/// sent to those clones (4A-thinned first), 4D-specialized, 4C-narrowed, and the rest of [`Lowered`].
fn lower_with_proofs(module: &Module, options: &LlvmBuildOptions, entries: Option<&[&str]>) -> Result<Lowered, LlvmError> {
    let module = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Native);
    let Some(facts) = options.proved_facts.as_ref() else {
        let (mir, dbg) = ll_lower(&module, options, entries, &std::collections::BTreeSet::new())?;
        return proof_seam::ll_thin(proof_seam::ll_specialize((mir, elide::ProofLink::default(), dbg)));
    };
    let mut el = elide::elide_proved_for_target(&module, sal_core::TargetId::Native, facts, entries, options.elide_smt);
    let (mut mir, mut dbg) = ll_lower(&el.module, options, entries, &el.certs.keys().cloned().collect())?;
    let link = sal_mir::fuse::fuse_linked(proof_seam::ll_link_proved(&mut mir, &mut el, entries, dbg.as_mut())?, &mut mir, dbg.is_none());
    proof_seam::ll_thin(proof_seam::ll_specialize((mir, link, dbg)))
}

/// Lower, emit, and compile a checked module into a native object with `clang` (first dropping
/// the contract checks `options.proved_facts` prove, and the body checks they certify).
// @sace-calls lower_with_proofs
pub fn compile_module_llvm_object(module: &Module, options: &LlvmBuildOptions) -> Result<LlvmArtifact, LlvmError> {
    let entries: Option<Vec<&str>> = options.entries.as_ref().map(|v| v.iter().map(String::as_str).collect());
    let (mir, link, dbg) = lower_with_proofs(module, options, entries.as_deref())?;
    compile::compile_mir_llvm_object_for_entries(&mir, options.opt, entries.as_deref(), link, dbg)
}

// @sace-calls lower_with_proofs
/// One line per function whose body checks `options.proved_facts` certify: `"<fn>: <n> body
/// check(s)"` when [`compile_module_llvm_object`] drops them, or why it drops none.
pub fn proved_body_report(module: &Module, options: &LlvmBuildOptions) -> Result<Vec<String>, LlvmError> {
    let entries: Option<Vec<&str>> = options.entries.as_ref().map(|v| v.iter().map(String::as_str).collect());
    Ok(lower_with_proofs(module, options, entries.as_deref())?.1.lines)
}

// @sace-calls lower_with_proofs
// @sace-calls emit_ir_proved
/// The LLVM IR text [`compile_module_llvm_object`] compiles, and one line per function whose
/// certified body checks are elided (`"<fn>: <n> body check(s)"`, or why none are).
pub fn emit_module_llvm_ir_with(module: &Module, options: &LlvmBuildOptions) -> Result<(String, Vec<String>), LlvmError> {
    let entries: Option<Vec<&str>> = options.entries.as_ref().map(|v| v.iter().map(String::as_str).collect());
    let (mir, mut link, dbg) = lower_with_proofs(module, options, entries.as_deref())?;
    let lines = std::mem::take(&mut link.lines);
    Ok((emit_ir_proved(&mir, options.opt, entries.as_deref(), link, dbg)?, lines))
}

/// Module-wide IR state shared by every function: string constants and declarations.
#[derive(Debug, Default)]
pub(crate) struct ModState {
    /// Exported functions with private implementations called directly from SAL.
    slice_bodies: BTreeMap<String, String>,
    strings: BTreeMap<Vec<u8>, usize>,
    pub(super) const_blobs: BTreeMap<(u32, Vec<u8>), usize>,
    decls: BTreeMap<String, String>,
    /// SSA return shape of each `internal` function returning a small plain aggregate.
    pub small_ret: BTreeMap<String, small_ret::LlSmallRet>,
    pub(super) unroll_fast_loops: bool,
    /// Number of unrolled fast loops; loop `k` (1-based) owns metadata nodes `!(2k-1)` / `!(2k)`.
    pub(super) fast_loops: u32,
    /// Some function slices a `List` (see [`sal_mir::mir::module_slices_lists`]); otherwise
    /// `sliceGet` never calls into the runtime.
    pub(super) list_slices: bool,
    /// Certified nodes and proved-total functions of the emitted module (see [`proof_seam`]).
    pub(super) proved: elide::ProvedNodes,
    total: std::collections::BTreeSet<String>,
    dbg: Option<debug::LlDebug>,
}

impl ModState {
    /// Private constant global holding `bytes`; returns its `@` name.
    pub fn string_const(&mut self, bytes: &[u8]) -> String {
        let next = self.strings.len();
        let idx = *self.strings.entry(bytes.to_vec()).or_insert(next);
        format!("@.sal.str.{idx}")
    }

    /// Record an external declaration once (the first declaration of a symbol wins).
    pub fn declare(&mut self, symbol: &str, ret: &str, params: &str) {
        self.decls
            .entry(symbol.to_string())
            .or_insert_with(|| format!("declare {ret} {}({params}) nounwind", global(symbol)));
    }
}

/// Quoted LLVM global identifier for a SAL symbol.
pub(crate) fn global(name: &str) -> String {
    format!("@\"{}\"", escape_bytes(name.as_bytes()))
}

// @sace-calls mangle_symbol
// @sace-calls extern_symbol
// @sace-calls internal_fn_symbol
/// Native symbol of a callable: externs keep their bare C name, SAL functions are mangled
/// (`verify_mir` guarantees these never collide); a reserved C name is only ever internal.
pub(crate) fn callable_symbol(name: &str, is_extern: bool) -> String {
    if is_extern { extern_symbol(name).to_string() } else { crate::plan::linkage::internal_fn_symbol(mangle_symbol(name)) }
}

pub(super) fn escape_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len());
    for &b in bytes {
        if (b.is_ascii_graphic() && b != b'"' && b != b'\\') || b == b' ' {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "\\{b:02X}");
        }
    }
    out
}

pub(crate) const fn scalar_llvm(repr: ScalarRepr) -> &'static str {
    match repr {
        ScalarRepr::I8 => "i8",
        ScalarRepr::I16 => "i16",
        ScalarRepr::I32 => "i32",
        ScalarRepr::I64 => "i64",
        ScalarRepr::I128 => "i128",
        ScalarRepr::F32 => "float",
        ScalarRepr::F64 => "double",
    }
}

// @sace-calls scalar_llvm
/// LLVM value type of a MIR type (`ptr` for aggregates).
pub(crate) fn llvm_ty(ty: &MirType) -> &'static str {
    ty.scalar_repr().map_or("ptr", scalar_llvm)
}

/// Natural byte size / alignment of a scalar in memory (its [`MirType::mem_repr`] width).
pub(crate) fn scalar_bytes(ty: &MirType) -> u32 {
    ty.mem_repr().map_or(8, ScalarRepr::bytes)
}

// @sace-calls scalar_llvm
/// LLVM in-memory type of a scalar MIR type (`i8` for a `Bool`; `ptr` for aggregates).
pub(crate) fn ll_mem_ty(ty: &MirType) -> &'static str {
    ty.mem_repr().map_or("ptr", scalar_llvm)
}

/// C ABI extension attribute for narrow integers (`Int8`/`Int16` -> `signext`,
/// `UInt8`/`UInt16` -> `zeroext`) required by Darwin AAPCS64 and RISC-V.
const fn ext_attr(ty: &MirType) -> &'static str {
    match ty {
        MirType::Int(IntWidth::Int8 | IntWidth::Int16) => "signext",
        MirType::Int(IntWidth::UInt8 | IntWidth::UInt16) => "zeroext",
        _ => "",
    }
}

/// ABI return type: aggregates return `i64 0` (value written through `sret`), extern `Unit` is `void`.
pub(crate) fn ret_llvm(ret: &MirType, is_extern: bool) -> &'static str {
    match ret {
        _ if ret.is_aggregate() => "i64",
        MirType::Unit if is_extern => "void",
        other => llvm_ty(other),
    }
}

// @sace-calls ext_attr
/// ABI return type with C ABI extension attribute (`signext i8`, `zeroext i16`, ...).
pub(crate) fn ret_sig_llvm(ret: &MirType, is_extern: bool) -> String {
    let ty = ret_llvm(ret, is_extern);
    match ext_attr(ret) {
        "" => ty.to_string(),
        attr => format!("{attr} {ty}"),
    }
}

// @sace-calls ext_attr
/// Scalar parameter/argument type with C ABI extension attribute (`i8 signext`, `i16 zeroext`, ...).
pub(crate) fn scalar_param_llvm(ty: &MirType) -> String {
    let base = llvm_ty(ty);
    match ext_attr(ty) {
        "" => base.to_string(),
        attr => format!("{base} {attr}"),
    }
}

/// `true` if the parameter is passed by address.
pub(crate) fn by_pointer(p: &MirParam) -> bool {
    crate::plan::entry::native_by_pointer(p.mode, &p.ty)
}

// @sace-calls scalar_param_llvm
/// Typed parameter list with MVS provenance attributes (`names = true` adds `%pN` / `%sret`).
/// With `escapes` (the body stores an array address into an `asSlice` view) pointer
/// parameters are not `nocapture`, since their address is copied into the view's base word.
pub(crate) fn param_list(mir: &MirModule, params: &[MirParam], ret: &MirType, names: bool, escapes: bool) -> String {
    let mut parts = Vec::with_capacity(params.len() + 1);
    let nocapture = if escapes { "" } else { " nocapture" };
    for (idx, p) in params.iter().enumerate() {
        let mut part = if by_pointer(p) {
            let size = if p.ty.is_aggregate() { mir.size_of(&p.ty) } else { scalar_bytes(&p.ty) };
            let readonly = if p.mode != ParamMode::Edit { " readonly" } else { "" };
            format!("ptr noalias{readonly}{nocapture} nonnull dereferenceable({size})")
        } else {
            scalar_param_llvm(&p.ty)
        };
        if names {
            let _ = write!(part, " %p{idx}");
        }
        parts.push(part);
    }
    if ret.is_aggregate() {
        let name = if names { " %sret" } else { "" };
        parts.push(format!("ptr noalias nocapture nonnull dereferenceable({}){name}", mir.size_of(ret)));
    }
    parts.join(", ")
}

// @sace-calls emit_mir_llvm_ir_for_entries
/// Emit a complete LLVM IR module for `mir`; `opt = Oz` adds `optsize minsize` to every function.
pub fn emit_mir_llvm_ir(mir: &MirModule, opt: LlvmOptLevel) -> Result<String, LlvmError> {
    emit_mir_llvm_ir_for_entries(mir, opt, None)
}

// @sace-calls emit_ir_proved
/// Emit a complete LLVM IR module for `mir`, marking non-entry helpers `internal` when `entries`
/// is `Some` (small plain aggregates returned by `internal` helpers travel as SSA values, and
/// [`inline::ll_force_inline`] picks the `alwaysinline` helpers for `opt`).
pub fn emit_mir_llvm_ir_for_entries(
    mir: &MirModule,
    opt: LlvmOptLevel,
    entries: Option<&[&str]>,
) -> Result<String, LlvmError> {
    emit_ir_proved(mir, opt, entries, elide::ProofLink::default(), None)
}

// @sace-calls ll_declare_extern
// @sace-calls from_entries
// @sace-calls fn_is_internal
// @sace-calls emit_function
// @sace-calls ret_sig_llvm
// @sace-calls module_fn_ranges
// @sace-calls small_agg_ret
// @sace-calls ll_force_inline
// @sace-calls ll_call_graph
// @sace-calls module_slices_lists
// @sace-calls ll_trailer
// @sace-calls ll_keep_total
// @sace-calls all_total
// @sace-calls ll_finish_module
// @sace-calls ll_reject_reserved_exports
// @sace-calls reaches_itself
/// [`emit_mir_llvm_ir_for_entries`] without the checks `proof` certifies, marking its total functions.
pub(crate) fn emit_ir_proved(mir: &MirModule, opt: LlvmOptLevel, entries: Option<&[&str]>, proof: elide::ProofLink, dbg: Option<debug::LlDebug>) -> Result<String, LlvmError> {
    let all_total = proof.all_total(mir);
    let exported = entries.map(|roots| EntryExports::from_entries(roots, mir.functions.iter().map(|f| f.name.as_str())));
    let fn_ranges = range::module_fn_ranges(mir);
    let list_slices = sal_mir::mir::module_slices_lists(mir);
    let mut st = ModState { unroll_fast_loops: opt == LlvmOptLevel::O3, list_slices, proved: proof.nodes, total: proof.total, dbg, ..ModState::default() };
    for ext in &mir.externs {
        ffi_call::ll_declare_extern(mir, &mut st, ext);
    }
    let internal: std::collections::BTreeSet<&str> = mir.functions.iter().filter(|f| f.linkage == MirLinkage::Internal).map(|f| f.name.as_str()).collect();
    let is_internal = |name: &str| internal.contains(name) || exported.as_ref().is_some_and(|x| x.fn_is_internal(name));
    linkage::ll_reject_reserved_exports(mir, &is_internal)?;
    for f in mir.functions.iter().filter(|f| is_internal(&f.name)) {
        if let Some(shape) = small_ret::small_agg_ret(mir, &f.ret, mir.scrubs.ret_qual(&f.name)) {
            st.small_ret.insert(f.name.clone(), shape);
        }
    }
    // Build after lower_with_proofs has removed certified clauses and redirected calls.
    let graph = inline::ll_call_graph(mir);
    let mut checked = std::collections::BTreeSet::new();
    for f in mir.functions.iter().filter(|f| !is_internal(&f.name)) {
        if crate::plan::entry::entry_needs_checks(f, crate::plan::entry::EntryTarget::Native) {
            checked.insert(&f.name);
        }
        if checked.contains(&f.name) || graph.sites.contains_key(f.name.as_str()) {
            st.slice_bodies.insert(f.name.clone(), format!(".sal.body.{}", mangle_symbol(&f.name)));
        }
    }
    let inline_once = inline::ll_force_inline(&graph, mir, opt, &|name| {
        is_internal(name) || (opt == LlvmOptLevel::O3 && st.slice_bodies.contains_key(name))
    });
    let mut fns = Vec::with_capacity(mir.functions.len());
    for f in &mir.functions {
        let attrs = func::LlFnAttrs {
            internal: is_internal(&f.name),
            inline: if inline_once.contains(&f.name) { "alwaysinline " } else if opt == LlvmOptLevel::O3 && graph.nodes[f.name.as_str()] <= 128
                && (is_internal(&f.name) || st.slice_bodies.contains_key(&f.name)) { "inlinehint " } else { "" },
            checked: checked.contains(&f.name),
            recursive: graph.reaches_itself(&f.name),
            total: st.total.contains(&f.name),
        };
        fns.push((f.name.as_str(), func::emit_function(mir, &mut st, f, attrs, &fn_ranges)?, attrs.total));
    }
    let (bodies, kept_all) = proof_seam::ll_keep_total(fns, &graph);
    let mut out = String::from("; SAL-MIR -> LLVM IR (sal-codegen)\nsource_filename = \"sal\"\n\n");
    for (bytes, idx) in &st.strings {
        let _ = writeln!(out, "@.sal.str.{idx} = private unnamed_addr constant [{} x i8] c\"{}\", align 1", bytes.len(), escape_bytes(bytes));
    }
    // @sace-calls emit_const_blobs
    st.emit_const_blobs(&mut out);
    out.push('\n');
    out.push_str(&bodies);
    for line in st.decls.values() {
        out.push_str(line);
        out.push('\n');
    }
    out.push('\n');
    proof_seam::ll_trailer(&mut out, &st, &bodies, opt, all_total && kept_all);
    // trap_if always puts the failing edge first. Loop IDs start at one.
    out.push_str("!0 = !{!\"branch_weights\", i32 1, i32 2000}\n");
    // Every fast loop gets its own `distinct` loop ID: LLVM treats a shared ID as one loop.
    for k in 1..=st.fast_loops {
        let (id, count) = (2 * k - 1, 2 * k);
        let _ = write!(out, "\n!{id} = distinct !{{!{id}, !{count}}}\n!{count} = !{{!\"llvm.loop.unroll.count\", i32 4}}");
    }
    if st.fast_loops > 0 { out.push('\n'); }
    ll_finish_module(&mut out, &mut st, mir);
    Ok(out)
}

mod float_math;
