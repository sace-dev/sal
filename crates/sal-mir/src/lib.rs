//! `SAL-MIR`: the structured, typed SAL middle IR, generic monomorphization, and the
//! declarative registry of every SAL compilation target. Pure Rust over `sal-core`: no
//! Cranelift, no emitters, no native backends.

#![forbid(unsafe_code)]

pub mod debug_map;
pub mod facts;
pub mod fir;
pub mod lower_abi;
pub mod mir;
pub mod mono;
pub mod rt_manifest;
pub mod spec;
mod spec_reach;
pub mod targets;
pub mod trap;
pub mod refined;

pub use mir::{MirError, MirModule, lower_module_to_mir};
pub use mono::{MonoError, monomorphize_module};
pub use trap::TrapCode;
pub use targets::{
    EmitTarget, TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec,
};
