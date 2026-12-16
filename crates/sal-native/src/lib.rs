//! Native SAL backends over `SAL-MIR`: ARM64 / x86-64 Cranelift JIT + AOT object, LLVM IR
//! release/size objects, the WebAssembly 1.0 binary backend, and the SAL runtime they link.

pub mod aot;
pub mod jit;
pub mod llvm;
pub(crate) mod plan;
pub mod runtime;
pub mod wasm;

pub use aot::{AotArtifact, AotError, compile_module_object};
pub use jit::{CompiledModule, JitError, compile_module_native};
pub use llvm::{
    LlvmArtifact, LlvmBuildOptions, LlvmError, LlvmOptLevel, compile_module_llvm_object,
    emit_module_llvm_ir,
};
pub use wasm::{
    MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WasmArtifact, WasmBuildOptions, WasmError,
    compile_module_wasm, compile_module_wasm_with_options,
};
