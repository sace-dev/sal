#![forbid(unsafe_code)]
//! Standalone native AOT object file builder (`cranelift-object`) and system linker helpers.

mod entry;
mod link;

pub use link::{build_runtime_staticlib, object_needs_sal_runtime};

use crate::jit::JitError;
use crate::jit::driver::{ClifTargetMode, define_mir, mir_error, native_mir};
use crate::jit::proofs::{ClifProofReport, ClifProofs};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_object::{ObjectBuilder, ObjectModule};
pub(crate) use link::run_tool_capture;
use sal_core::ast::Module;
use sal_mir::elide::ProvedNodes;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::Path;
use std::time::Instant;
use thiserror::Error;

/// Errors returned while compiling a SAL module into a native object file or linking it.
#[derive(Debug, Error)]
pub enum AotError {
    #[error("Cranelift ISA configuration error: {0}")]
    Isa(String),
    #[error("Cranelift object module error: {0}")]
    Module(String),
    #[error("object file emission error: {0}")]
    ObjectEmit(String),
    #[error("AOT lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("I/O error during AOT build: {0}")]
    Io(String),
    #[error("external tool `{tool}` failed ({status}): {stderr}")]
    ToolFailed {
        tool: String,
        status: String,
        stderr: String,
    },
}

/// Output of compiling a verified SAL module into a relocatable native object file (`.o`).
#[derive(Debug, Clone)]
pub struct AotArtifact {
    pub object_bytes: Vec<u8>,
    pub target_triple: String,
    pub compile_micros: u128,
    pub exports: Vec<String>,
}

// @sace-calls mangle_symbol
/// Object-file symbol of a SAL function: namespaced names (`bank::open`) become the C identifier
/// `sal_ns_4bank4open` (length-prefixed segments, shared with the LLVM backend); top-level names
/// are unchanged unless they would collide with that prefix.
#[must_use]
pub fn object_symbol(name: &str) -> String {
    sal_mir::mir::mangle_symbol(name)
}

/// Map a shared Cranelift lowering error onto the AOT error space.
fn aot_error(err: JitError) -> AotError {
    match err {
        JitError::Isa(m) => AotError::Isa(m),
        JitError::Lower { function, message } => AotError::Lower { function, message },
        other => AotError::Module(other.to_string()),
    }
}

/// Compile a checked SAL module into a standalone relocatable native object file (`.o`).
/// The module is lowered through `SAL-MIR` (namespaces resolved, generics monomorphized,
/// contracts and `Own<T>` drops made explicit); `test` items are skipped.
// @sace-calls compile_module_object_for_entries
pub fn compile_module_object(sal_mod: &Module) -> Result<AotArtifact, AotError> {
    compile_module_object_for_entries(sal_mod, None)
}

// @sace-calls object_for_isa
/// [`compile_module_object`] tree-shaken to `entries` (`sal build --entry`): only the entry
/// functions are exported, every other function is `Linkage::Local` (a reserved name such as
/// `memset` becomes `.sal.fn.memset`), exactly like the LLVM backend, so two objects built
/// with `--entry` link into one binary.
pub fn compile_module_object_for_entries(sal_mod: &Module, entries: Option<&[&str]>) -> Result<AotArtifact, AotError> {
    let isa_builder = cranelift_native::builder().map_err(|e| AotError::Isa(e.to_string()))?;
    object_for_isa(sal_mod, isa_builder, entries)
}

/// Package a compiled `.o` object file into a static library archive (`.a`) via `ar rcs`.
pub fn link_static_lib(obj_path: &Path, archive_path: &Path) -> Result<(), AotError> {
    let _ = run_tool_capture(
        OsStr::new("ar"),
        &[
            OsStr::new("rcs"),
            archive_path.as_os_str(),
            obj_path.as_os_str(),
        ],
    )?;
    Ok(())
}

/// Link a compiled `.o` object file with extra static archives, linker flags, and a C `main` harness.
pub fn link_c_harness_with_libs(
    obj_path: &Path,
    extra_libs: &[&Path],
    extra_flags: &[String],
    c_main: &str,
    exe_path: &Path,
) -> Result<(), AotError> {
    let mut harness_name = exe_path
        .file_name()
        .map(OsString::from)
        .unwrap_or_else(|| OsString::from("sal_aot"));
    harness_name.push(".harness.c");
    let c_path = exe_path.with_file_name(harness_name);
    fs::write(&c_path, c_main)
        .map_err(|e| AotError::Io(format!("write C harness `{}`: {e}", c_path.display())))?;
    let mut args: Vec<&OsStr> = Vec::with_capacity(4 + extra_libs.len() + extra_flags.len());
    args.push(c_path.as_os_str());
    args.push(obj_path.as_os_str());
    for lib in extra_libs {
        args.push(lib.as_os_str());
    }
    for flag in extra_flags {
        args.push(OsStr::new(flag));
    }
    args.push(OsStr::new("-o"));
    args.push(exe_path.as_os_str());
    let link_res = run_tool_capture(OsStr::new("cc"), &args);
    let _ = fs::remove_file(&c_path);
    link_res.map(|_| ())
}

/// Link a compiled `.o` object file with a C `main` harness into a standalone executable via `cc`.
///
/// Automatically links the SAL C-ABI runtime staticlib when the object or harness references `sal_rt_*`.
pub fn link_c_harness(obj_path: &Path, c_main: &str, exe_path: &Path) -> Result<(), AotError> {
    if !object_needs_sal_runtime(obj_path, c_main)? {
        return link_c_harness_with_libs(obj_path, &[], &[], c_main, exe_path);
    }
    let mut rt_name = OsString::from("lib");
    rt_name.push(exe_path.file_name().unwrap_or_else(|| OsStr::new("sal_aot")));
    rt_name.push("_sal_rt.a");
    let rt_path = exe_path.with_file_name(rt_name);
    let flags = build_runtime_staticlib(&rt_path)?;
    let link_res = link_c_harness_with_libs(obj_path, &[&rt_path], &flags, c_main, exe_path);
    let _ = fs::remove_file(&rt_path);
    link_res
}

/// Return `true` if raw relocatable object bytes reference any `sal_rt_*` runtime symbol.
#[must_use]
pub fn object_bytes_need_sal_runtime(object_bytes: &[u8]) -> bool {
    object_bytes.windows(7).any(|w| w == b"sal_rt_")
}

impl AotArtifact {
    /// Return `true` if this object artifact references any `sal_rt_*` runtime symbol.
    #[must_use]
    pub fn needs_sal_runtime(&self) -> bool {
        object_bytes_need_sal_runtime(&self.object_bytes)
    }
}

/// Companion `libsal_rt.a` static archive and native linker flags emitted beside an AOT `.o`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeLinkInfo {
    pub archive_path: std::path::PathBuf,
    pub native_flags: Vec<String>,
}

/// If `obj_path` references `sal_rt_*`, build `libsal_rt.a` beside it and return link metadata.
pub fn ensure_runtime_staticlib_for_object(
    obj_path: &Path,
) -> Result<Option<RuntimeLinkInfo>, AotError> {
    if !link::object_needs_sal_runtime(obj_path, "")? {
        return Ok(None);
    }
    let archive_path = obj_path.with_file_name("libsal_rt.a");
    let native_flags = build_runtime_staticlib(&archive_path)?;
    Ok(Some(RuntimeLinkInfo {
        archive_path,
        native_flags,
    }))
}

// @sace-calls mir_object_for_isa
/// Compile already-lowered `SAL-MIR` exactly as given (no `native_mir` rewrite, like
/// `llvm::compile_mir_llvm_object`) into a relocatable native object file (`.o`).
pub fn compile_mir_object(mir: &sal_mir::mir::MirModule) -> Result<AotArtifact, AotError> {
    let isa_builder = cranelift_native::builder().map_err(|e| AotError::Isa(e.to_string()))?;
    mir_object_for_isa(mir, &ProvedNodes::new(), isa_builder, Instant::now(), None)
}

// @sace-calls compile_module_object_for_entries
// @sace-calls clif_proved_mir
// @sace-calls mir_object_for_isa
/// [`compile_module_object_for_entries`] with the checks `proofs` certify left out (plain
/// `sal build --proofs`, see [`crate::jit::proofs`]); `proofs: None` is exactly the plain build.
///
/// # Errors
///
/// Returns [`AotError`] if lowering, linking or compiling the module fails.
pub fn compile_module_object_with_proofs(sal_mod: &Module, entries: Option<&[&str]>, proofs: Option<ClifProofs<'_>>) -> Result<(AotArtifact, ClifProofReport), AotError> {
    let Some(proofs) = proofs else {
        return compile_module_object_for_entries(sal_mod, entries).map(|a| (a, ClifProofReport::default()));
    };
    let start = Instant::now();
    let isa_builder = cranelift_native::builder().map_err(|e| AotError::Isa(e.to_string()))?;
    let p = crate::jit::proofs::clif_proved_mir(sal_mod, entries, proofs).map_err(|e| aot_error(mir_error(e)))?;
    let artifact = mir_object_for_isa(&p.mir, &p.proved, isa_builder, start, entries)?;
    Ok((artifact, p.report))
}

// @sace-calls lower_module_to_mir
// @sace-calls mir_error
// @sace-calls aot_error
// @sace-calls native_mir
// @sace-calls mir_object_for_isa
fn object_for_isa(sal_mod: &Module, isa_builder: cranelift_codegen::isa::Builder, entries: Option<&[&str]>) -> Result<AotArtifact, AotError> {
    let start = Instant::now();
    let sal_mod = sal_core::resolve_module_for_target_cow(sal_mod, sal_core::TargetId::Native);
    let mir = sal_mir::mir::lower_module_to_mir(&sal_mod, entries).and_then(native_mir).map_err(|e| aot_error(mir_error(e)))?;
    mir_object_for_isa(&mir, &ProvedNodes::new(), isa_builder, start, entries)
}

// @sace-calls aot_error
// @sace-calls declare_aot
// @sace-calls define_mir
// @sace-calls define_aot_guards
// @sace-calls define_aot_stack_floor
/// Exports that take views get checked entry guards (see [`entry`]); SAL calls skip them.
/// The thread-local recursion floor of the stack guard needs the object format's TLS model.
/// With `entries`, only those functions are exported. No check is emitted at a `proved` node.
fn mir_object_for_isa(
    mir: &sal_mir::mir::MirModule,
    proved: &ProvedNodes,
    isa_builder: cranelift_codegen::isa::Builder,
    start: Instant,
    entries: Option<&[&str]>,
) -> Result<AotArtifact, AotError> {
    let mut flag_builder = settings::builder();
    let opt = if mir.functions.len() >= 64 { "none" } else { "speed" };
    flag_builder.set("opt_level", opt).map_err(|e| AotError::Isa(e.to_string()))?;
    if cfg!(not(debug_assertions)) {
        flag_builder.set("enable_verifier", "false").map_err(|e| AotError::Isa(e.to_string()))?;
    }
    flag_builder.set("enable_llvm_abi_extensions", "true").map_err(|e| AotError::Isa(e.to_string()))?;
    flag_builder.set("is_pic", "true").map_err(|e| AotError::Isa(e.to_string()))?;
    let tls = match format!("{:?}", isa_builder.triple().binary_format).as_str() { "Macho" => "macho", "Coff" => "coff", _ => "elf_gd" };
    flag_builder.set("tls_model", tls).map_err(|e| AotError::Isa(e.to_string()))?;
    let isa = isa_builder.finish(settings::Flags::new(flag_builder)).map_err(|e| AotError::Isa(e.to_string()))?;
    let target_triple = isa.triple().to_string();
    let frontend_config = isa.frontend_config();
    let ptr_ty = isa.pointer_type();
    let builder = ObjectBuilder::new(isa, "sal_aot_module", cranelift_module::default_libcall_names())
        .map_err(|e| AotError::Module(e.to_string()))?;
    let mut obj_mod = ObjectModule::new(builder);
    let (declared, guards) = entry::declare_aot(&mut obj_mod, mir, ptr_ty, entries).map_err(aot_error)?;
    define_mir(&mut obj_mod, mir, proved, &declared, ptr_ty, frontend_config, ClifTargetMode::Aot, None).map_err(aot_error)?;
    entry::define_aot_guards(&mut obj_mod, mir, &declared, &guards, ptr_ty, frontend_config).map_err(aot_error)?;
    crate::jit::stack_guard::define_aot_stack_floor(&mut obj_mod).map_err(aot_error)?;
    let product = obj_mod.finish();
    let object_bytes = product.emit().map_err(|e| AotError::ObjectEmit(e.to_string()))?;
    Ok(AotArtifact {
        object_bytes,
        target_triple,
        compile_micros: start.elapsed().as_micros(),
        exports: declared.exports,
    })
}

/// With cranelift-codegen/arm64 enabled, exercise AArch64 instruction
/// selection even on an x86 build host (and conversely for x86).
#[test]
fn wide_cross_isa() -> Result<(), String> {
    let src = "
function wide(x: Int128, y: Int128, count: UInt32) returns Int128
  let d = (x * y) / y
  let m = x % y
  let a = rotateRight(x, count) + (m >> count)
  return (a - d) + (popCount(a) as Int128)
end
function unsignedWide(x: UInt128, k: UInt128) returns UInt128
  return ((x << k) | (x >> k)) ^ rotateLeft(x, k)
end";
    let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
    sal_core::check_module(&module).map_err(|e| e.to_string())?;
    let mut tested = 0;
    for target in ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"] {
        let triple = target.parse().map_err(|e| format!("{e:?}"))?;
        let Ok(builder) = cranelift_codegen::isa::lookup(triple) else { continue };
        let artifact = object_for_isa(&module, builder, None).map_err(|e| e.to_string())?;
        assert_eq!(artifact.target_triple, target);
        assert!(!artifact.object_bytes.is_empty());
        eprintln!("emitted {target}");
        tested += 1;
    }
    assert!(tested > 0);
    Ok(())
}
