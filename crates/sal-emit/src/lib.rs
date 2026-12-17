//! Multi-target SAL source emitters over `SAL-MIR`: C11 (+ public header), idiomatic Rust,
//! Swift 6, Kotlin, browser ES2022 JS, IEC 61131-3 Structured Text, and WebGPU WGSL, plus the
//! Lean 4 and Quint verification extractions over `FIR`. Pure Rust over `sal-core` +
//! `sal-mir`: no Cranelift, no native backends.

#![forbid(unsafe_code)]

pub mod emit;

pub use emit::{
    ALL_EMIT_TARGETS, CEmitOptions, EmitError, EmitProofs, EmitTarget, JsProvedEmit,
    LeanEmitOptions, LeanEmitted, QuintEmitOptions, RustProvedEmit, WgslProvedEmit,
    emit_c_with_options, emit_js_with_proofs, emit_lean, emit_lean_from_module, emit_module,
    emit_module_with_proofs, emit_quint, emit_quint_from_module, emit_rust_with_proofs,
    emit_wgsl_with_proofs, quint_module_name,
};
