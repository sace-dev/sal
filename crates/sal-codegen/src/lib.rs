//! SAL code generation facade: re-exports `SAL-MIR` (`sal-mir`), the multi-target source
//! emitters (`sal-emit`), and the native backends (`sal-native`: Cranelift JIT + AOT object,
//! LLVM IR release/size objects, WebAssembly 1.0 binary, and the SAL runtime).

#![forbid(unsafe_code)]

pub use sal_emit::emit;
pub use sal_mir::{mir, mono, targets};
pub use sal_native::{aot, jit, llvm, runtime, wasm};

pub use aot::{AotArtifact, AotError, compile_module_object};
pub use emit::{EmitError, EmitTarget, emit_module};
pub use jit::{CompiledModule, JitError, compile_module_native};
pub use llvm::{
    LlvmArtifact, LlvmBuildOptions, LlvmError, LlvmOptLevel, compile_module_llvm_object,
    emit_module_llvm_ir,
};
pub use mir::{MirError, MirModule, lower_module_to_mir};
pub use mono::{MonoError, monomorphize_module};
pub use targets::{TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec};
pub use wasm::{MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WasmArtifact, WasmBuildOptions, WasmError, compile_module_wasm, compile_module_wasm_with_options};
