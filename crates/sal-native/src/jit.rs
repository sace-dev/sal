//! Native ARM64 / x86-64 Cranelift JIT driven by `SAL-MIR`.
//!
//! Every entry point lowers the checked module with [`sal_mir::mir::lower_module_to_mir`]
//! (namespace resolution, monomorphization, contracts, `Own<T>` drops, `Decimal128` frame
//! policy, `--entry` tree-shaking) and then lowers the verified `SAL-MIR` to Cranelift IR with
//! the shared [`driver`] (also used by the AOT object backend). The float → int cast bounds in
//! `checked_cast` are shared with the LLVM backend.

use thiserror::Error;

#[forbid(unsafe_code)]
pub(crate) mod arrays;

#[forbid(unsafe_code)]
mod bits;

#[forbid(unsafe_code)]
mod builtins;

#[forbid(unsafe_code)]
pub(crate) mod checked;

#[forbid(unsafe_code)]
pub(crate) mod checked_cast;

#[forbid(unsafe_code)]
mod container_words;

#[forbid(unsafe_code)]
mod control;

#[forbid(unsafe_code)]
pub(crate) mod driver;

#[forbid(unsafe_code)]
mod entry;

#[forbid(unsafe_code)]
mod expr;

#[forbid(unsafe_code)]
mod ffi_call;

#[forbid(unsafe_code)]
mod law_prop;

#[forbid(unsafe_code)]
mod lower;

#[forbid(unsafe_code)]
mod own;

#[forbid(unsafe_code)]
pub mod proofs;

#[forbid(unsafe_code)]
pub(crate) mod secret_scrub;

#[forbid(unsafe_code)]
mod slices;

/// `#[unsafe(no_mangle)]` runtime export `__sal_rt_stack_guard`, so not `forbid(unsafe_code)`.
pub(crate) mod stack_guard;

#[cfg(test)]
mod trap_code_tests;

pub use entry::{TestOutcomes, run_module_tests_native};
pub use law_prop::{LawCallOutcome, LawHarnessModule, compile_law_harnesses_native};
pub use proofs::{ClifProofReport, ClifProofs, compile_module_native_with_proofs, proved_report_native};
pub use trap_sites::compile_module_native_located;
use sal_mir::mir::{MirModule, MirType};
use cranelift_codegen::ir::{Type, types};
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::FuncId;
use driver::{ClifTargetMode, declare_mir, define_mir};
use sal_core::ast::{Module, ParamMode};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock, PoisonError};
use std::time::Instant;

/// Extra C symbols a host registered for every later JIT build: the trusted `sal_std_*`
/// standard-library externs `sal-cli` links in (`sal-native` never depends on them). Addresses
/// are kept as exposed `usize`s so the table is `Send + Sync`.
static EXTRA_JIT_SYMBOLS: OnceLock<Mutex<BTreeMap<&'static str, usize>>> = OnceLock::new();

/// Register `(C symbol, function address)` pairs that every later [`compile_module_native`] (so
/// `sal run` / `sal test`) resolves an `extern function` against, next to the `sal_rt_*`
/// runtime. Only non-null `sal_std_*` names ([`sal_core::symbols::STD_EXTERN_PREFIX`]) are kept:
/// anything else is ignored, so a host can never shadow a runtime symbol. Registering a name
/// again replaces its address. Thread-safe; a poisoned table is recovered, never a panic.
pub fn register_extra_jit_symbols(syms: &[(&'static str, *const u8)]) {
    let table = EXTRA_JIT_SYMBOLS.get_or_init(Mutex::default);
    let mut map = table.lock().unwrap_or_else(PoisonError::into_inner);
    for &(name, ptr) in syms {
        if name.starts_with(sal_core::symbols::STD_EXTERN_PREFIX) && !ptr.is_null() {
            map.insert(name, ptr.expose_provenance());
        }
    }
}

/// Every symbol registered by [`register_extra_jit_symbols`], in name order.
#[must_use]
pub fn extra_jit_symbols() -> Vec<(&'static str, *const u8)> {
    let Some(table) = EXTRA_JIT_SYMBOLS.get() else {
        return Vec::new();
    };
    let map = table.lock().unwrap_or_else(PoisonError::into_inner);
    map.iter().map(|(&name, &addr)| (name, std::ptr::with_exposed_provenance::<u8>(addr))).collect()
}

#[derive(Debug, Error)]
pub enum JitError {
    #[error("Cranelift ISA error: {0}")]
    Isa(String),
    #[error("Cranelift module error: {0}")]
    Module(String),
    #[error("lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("runtime arithmetic or trap error in `{name}`: {message}")]
    RuntimeTrap { name: String, message: String },
    #[error("function `{0}` not found in compiled module")]
    FunctionNotFound(String),
    #[error("function `{name}` expects {expected} scalar arg(s), got {actual}")]
    ArityMismatch { name: String, expected: usize, actual: usize },
    #[error("signature mismatch calling `{name}`: {message}")]
    SignatureMismatch { name: String, message: String },
    #[error("unsupported arity {0} for direct scalar call (max 6)")]
    TooManyArgs(usize),
}

/// Result of [`CompiledModule::call_word_array`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WordCall {
    Returned(i64),
    /// The call trapped with this `TRAP_*` code (see [`crate::runtime::take_trap`]).
    Trapped(u8),
}

struct ExportedFn {
    func_id: FuncId,
    params: Vec<MirType>,
    ret: MirType,
    has_edit_param: bool,
}

pub struct CompiledModule {
    module: JITModule,
    exports: BTreeMap<String, ExportedFn>,
    pub compile_micros: u128,
    pub target_triple: String,
    /// Located trap sites (see [`CompiledModule::trap_sites`]).
    trap_sites: Vec<sal_mir::trap_site::TrapSiteInfo>,
}

// @sace-calls take_trap_info
// @sace-calls trap_message
macro_rules! invoke_c_scalar {
    ($module:expr, $name:expr, $ptr:expr, $args:expr, $t:ty) => {{
        let top_mark = crate::runtime::sal_rt_dec_mark();
        let val = match $args.len() {
            0 => std::mem::transmute::<*const u8, extern "C" fn() -> $t>($ptr)(),
            1 => std::mem::transmute::<*const u8, extern "C" fn($t) -> $t>($ptr)($args[0]),
            2 => std::mem::transmute::<*const u8, extern "C" fn($t, $t) -> $t>($ptr)($args[0], $args[1]),
            3 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2]),
            4 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3]),
            5 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3], $args[4]),
            6 => std::mem::transmute::<*const u8, extern "C" fn($t, $t, $t, $t, $t, $t) -> $t>($ptr)($args[0], $args[1], $args[2], $args[3], $args[4], $args[5]),
            n => return Err(JitError::TooManyArgs(n)),
        };
        if let Some((code, site)) = crate::runtime::take_trap_info() {
            let _ = crate::runtime::sal_rt_dec_release_from(top_mark, -1);
            return Err(JitError::RuntimeTrap { name: $name.to_string(), message: $module.trap_message(code, site) });
        }
        Ok(val)
    }};
}

impl CompiledModule {
    fn resolve_callable(
        &self,
        name: &str,
        arg_count: usize,
        expected_ty: Type,
    ) -> Result<*const u8, JitError> {
        let exported = self.exports.get(name)
            .ok_or_else(|| JitError::FunctionNotFound(name.to_string()))?;
        if exported.has_edit_param {
            return Err(JitError::SignatureMismatch {
                name: name.to_string(),
                message: "direct scalar call does not support edit parameters".to_string(),
            });
        }
        if arg_count != exported.params.len() {
            return Err(JitError::ArityMismatch {
                name: name.to_string(), expected: exported.params.len(), actual: arg_count,
            });
        }
        if arg_count > 6 {
            return Err(JitError::TooManyArgs(arg_count));
        }
        let matches_ty = |ty: &MirType| ty.scalar_repr().map(driver::repr_type) == Some(expected_ty);
        if !matches_ty(&exported.ret) || !exported.params.iter().all(matches_ty) {
            return Err(JitError::SignatureMismatch {
                name: name.to_string(),
                message: format!("expected all `{expected_ty}` params and return"),
            });
        }
        let _ = crate::runtime::sal_rt_take_arith_error();
        Ok(self.module.get_finalized_function(exported.func_id))
    }

    // @sace-calls resolve_callable
    pub fn call_i64(&self, name: &str, args: &[i64]) -> Result<i64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I64)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, i64) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u64(&self, name: &str, args: &[u64]) -> Result<u64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I64)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, u64) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i32(&self, name: &str, args: &[i32]) -> Result<i32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I32)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, i32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u32(&self, name: &str, args: &[u32]) -> Result<u32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I32)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, u32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i16(&self, name: &str, args: &[i16]) -> Result<i16, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I16)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, i16) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u16(&self, name: &str, args: &[u16]) -> Result<u16, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I16)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, u16) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_i8(&self, name: &str, args: &[i8]) -> Result<i8, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I8)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, i8) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_u8(&self, name: &str, args: &[u8]) -> Result<u8, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::I8)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, u8) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_f32(&self, name: &str, args: &[f32]) -> Result<f32, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::F32)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, f32) } // SAFETY: verified by resolve_callable.
    }
    pub fn call_f64(&self, name: &str, args: &[f64]) -> Result<f64, JitError> {
        let ptr = self.resolve_callable(name, args.len(), types::F64)?;
        unsafe { invoke_c_scalar!(self, name, ptr, args, f64) } // SAFETY: verified by resolve_callable.
    }
    // @sace-calls take_trap
    /// Call `name(words: Array<Int, N>) returns Int` with `N == words.len()`, passing the words
    /// by reference, and report a trap with its `TRAP_*` code instead of an error.
    ///
    /// # Errors
    /// [`JitError::FunctionNotFound`] or [`JitError::SignatureMismatch`] when `name` is not such
    /// a function.
    pub fn call_word_array(&self, name: &str, words: &[i64]) -> Result<WordCall, JitError> {
        let exported = self.exports.get(name).ok_or_else(|| JitError::FunctionNotFound(name.to_string()))?;
        let int64 = MirType::Int(IntWidth::Int64);
        let takes_words = matches!(exported.params.as_slice(), [MirType::Array(elem, n)] if **elem == int64 && *n == words.len());
        if !takes_words || exported.ret != int64 || exported.has_edit_param {
            return Err(JitError::SignatureMismatch {
                name: name.to_string(),
                message: format!("expected `(Array<Int, {}>) returns Int`", words.len()),
            });
        }
        let _ = crate::runtime::take_trap();
        let ptr = self.module.get_finalized_function(exported.func_id);
        // SAFETY: the export takes exactly one read-only by-reference `Array<Int64, N>` (a
        // pointer to `N` contiguous 8-byte words, `N == words.len()`) and returns an `i64` in the
        // host C ABI, as checked above; `words` outlives the call and is never written.
        let ret = unsafe { std::mem::transmute::<*const u8, extern "C" fn(*const i64) -> i64>(ptr)(words.as_ptr()) };
        Ok(crate::runtime::take_trap().map_or(WordCall::Returned(ret), WordCall::Trapped))
    }

    pub fn function_names(&self) -> Vec<&str> {
        self.exports.keys().map(String::as_str).collect()
    }
}

struct JitBuildState {
    jit_module: JITModule,
    target_triple: String,
    ptr_ty: Type,
    frontend_config: TargetFrontendConfig,
    registered_symbols: BTreeSet<&'static str>,
    mir: MirModule,
    /// `--proofs` certified nodes of `mir` (empty without `--proofs`).
    proved: sal_mir::elide::ProvedNodes,
    /// Located-trap spans and site table (`None`: unlocated traps).
    sites: Option<trap_sites::JitSiteTable>,
}

impl JitBuildState {
    // @sace-calls finish
    // @sace-calls new
    // @sace-calls __sal_rt_stack_guard
    // @sace-calls extra_jit_symbols
    // @sace-calls sal_rt_set_trap_site
    /// Configure the host ISA (PIC on x86-64, non-colocated libcalls for long-range
    /// relocations) and register every `sal_rt_*` runtime symbol plus every registered extra
    /// `sal_std_*` symbol. `Secret<T>` arrives as `T` and is scrubbed at each `Drop` (SAL 1.1.4
    /// Track C).
    fn prepare(mir: MirModule) -> Result<Self, JitError> {
        let mut flag_builder = settings::builder();
        flag_builder.set("opt_level", "speed").map_err(|e| JitError::Isa(e.to_string()))?;
        if cfg!(not(debug_assertions)) {
            flag_builder.set("enable_verifier", "false").map_err(|e| JitError::Isa(e.to_string()))?;
        }
        flag_builder.set("enable_llvm_abi_extensions", "true").map_err(|e| JitError::Isa(e.to_string()))?;
        flag_builder.set("use_colocated_libcalls", "false").map_err(|e| JitError::Isa(e.to_string()))?;
        let is_pic = if cfg!(target_arch = "x86_64") { "true" } else { "false" };
        flag_builder.set("is_pic", is_pic).map_err(|e| JitError::Isa(e.to_string()))?;
        let isa = cranelift_native::builder()
            .map_err(|e| JitError::Isa(e.to_string()))?
            .finish(settings::Flags::new(flag_builder))
            .map_err(|e| JitError::Isa(e.to_string()))?;
        let target_triple = isa.triple().to_string();
        let frontend_config = isa.frontend_config();
        let ptr_ty = isa.pointer_type();
        let mut builder = JITBuilder::with_isa(isa, cranelift_module::default_libcall_names());
        // @sace-calls libm_jit_symbols
        // @sace-calls law_step
        builder.symbol("$sal_law_step", law_prop::law_step as *const u8);
        builder.symbol("__sal_rt_stack_guard", stack_guard::__sal_rt_stack_guard as *const u8);
        builder.symbol(trap_sites::SET_TRAP_SITE, crate::runtime::sal_rt_set_trap_site as *const u8);
        let mut registered_symbols = BTreeSet::new();
        let libm = float_math::libm_jit_symbols();
        for (name, ptr) in crate::runtime::runtime_symbols().into_iter().chain(libm).chain(extra_jit_symbols()) {
            builder.symbol(name, ptr);
            registered_symbols.insert(name);
        }
        Ok(Self { jit_module: JITModule::new(builder), target_triple, ptr_ty, frontend_config, registered_symbols, mir, proved: sal_mir::elide::ProvedNodes::new(), sites: None })
    }

    // @sace-calls declare_mir
    // @sace-calls define_mir
    // @sace-calls into_sites
    /// Declare, lower, define, and finalize every function of the `SAL-MIR` module.
    fn finish(mut self, start: Instant) -> Result<CompiledModule, JitError> {
        let registered = &self.registered_symbols;
        let declared = declare_mir(&mut self.jit_module, &self.mir, self.ptr_ty, |s| registered.contains(s))?;
        define_mir(&mut self.jit_module, &self.mir, &self.proved, &declared, self.ptr_ty, self.frontend_config, ClifTargetMode::Jit, self.sites.as_ref())?;
        self.jit_module.finalize_definitions().map_err(|e| JitError::Module(e.to_string()))?;
        let mut exports = BTreeMap::new();
        for f in &self.mir.functions {
            let Some(&func_id) = declared.func_ids.get(&f.name) else {
                return Err(JitError::FunctionNotFound(f.name.clone()));
            };
            let exported = ExportedFn {
                func_id,
                params: f.params.iter().map(|p| p.ty.clone()).collect(),
                ret: f.ret.clone(),
                has_edit_param: f.params.iter().any(|p| p.mode == ParamMode::Edit),
            };
            exports.insert(f.name.clone(), exported);
        }
        Ok(CompiledModule {
            module: self.jit_module,
            exports,
            compile_micros: start.elapsed().as_micros(),
            target_triple: self.target_triple,
            trap_sites: self.sites.map(trap_sites::JitSiteTable::into_sites).unwrap_or_default(),
        })
    }
}

// @sace-calls compile_module_native_located
/// Lower `sal_mod` to `SAL-MIR` (tree-shaken to `entries`), apply the native-only direct
/// ownership pass, and JIT-compile it with located runtime traps (bare `line L:C`).
fn compile_mir_entries(sal_mod: &Module, entries: Option<&[&str]>) -> Result<CompiledModule, JitError> {
    compile_module_native_located(sal_mod, entries, &sal_mir::debug_map::DebugSources::default())
}

// @sace-calls compile_mir_entries
/// Compile every function of a checked module. Namespaced items are resolved to their
/// qualified names (`bank::open`), generics are monomorphized and `test` items are skipped.
pub fn compile_module_native(sal_mod: &Module) -> Result<CompiledModule, JitError> {
    compile_mir_entries(sal_mod, None)
}

// @sace-calls compile_mir_entries
/// Compile only the functions and externs transitively reachable from `entries`
/// (qualified names such as `bank::open` for namespaced functions).
pub fn compile_module_native_entries(sal_mod: &Module, entries: &[&str]) -> Result<CompiledModule, JitError> {
    compile_mir_entries(sal_mod, Some(entries))
}

/// Compile only the functions and externs transitively reachable from a single `entry` function.
pub fn compile_module_native_for_entry(sal_mod: &Module, entry: &str) -> Result<CompiledModule, JitError> {
    compile_module_native_entries(sal_mod, &[entry])
}

#[forbid(unsafe_code)]
mod wide;

#[forbid(unsafe_code)]
mod float_math;

#[forbid(unsafe_code)]
mod trap_sites;
