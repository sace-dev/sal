//! `SAL-MIR`: the structured, typed SAL middle IR, generic monomorphization, and the
//! declarative registry of every SAL compilation target. Pure Rust over `sal-core`: no
//! Cranelift, no emitters, no native backends.

#![forbid(unsafe_code)]

pub mod debug_map;
pub mod elide;
pub mod facts;
pub mod fir;
pub mod lower_abi;
pub mod mir;
pub mod mono;
pub mod opt;
pub mod rt_manifest;
pub mod spec;
mod spec_reach;
pub mod targets;
pub mod trap;
pub mod refined;

/// Wave 4B-2 proved-`Exclusive` `Own<T>` boxes, run only by `--release` / `--size` / `--proofs` builds.
#[path = "opt/excl_cow.rs"]
pub mod excl_cow;

/// Wave 4D certified pure loop fusion, run only by `--release` / `--size` builds with `--proofs`.
#[path = "opt/fuse.rs"]
pub mod fuse;

/// Wave 4B-1 stack promotion of non-escaping bounded heap locals (`--release` / `--size` / `--proofs` only).
#[path = "opt/stack_promo.rs"]
pub mod stack_promo;

pub mod spec_spans;
pub mod trap_site;

pub use mir::{MirError, MirModule, lower_module_to_mir};
pub use mono::{MonoError, monomorphize_module};
pub use trap::TrapCode;
pub use targets::{
    EmitTarget, TARGET_SPECS, TargetCapabilities, TargetId, TargetSpec, TargetTier, target_spec,
};
