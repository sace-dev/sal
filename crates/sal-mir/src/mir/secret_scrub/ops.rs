//! The one flat, ordered scrub sequence every scrubbing backend runs at a secret `Drop`
//! ([`super::drop_scrub`]). [`ScrubOpPlan::new`] fixes the three-phase order once, here:
//!
//! 1. [`ScrubOp::RuntimeScrub`]: every secret handle buffer (`sal_rt_secret_scrub_{str,bytes}`)
//!    and `Own` box (`sal_rt_own_scrub`, after the buffers inside its payload), choice fields only
//!    behind their [`ScrubGuard`]s, while the tags and handles are still intact;
//! 2. [`ScrubOp::OwnDrop`]: the ordinary `Own` release, for values that own boxes;
//! 3. [`ScrubOp::VolatileZero`]: every secret byte range and handle slot of the dead value.
//!
//! Backends are mechanical loops over [`ScrubOpPlan::ops`]: the LLVM, Cranelift JIT / AOT, WASM
//! and C11 backends execute the same sequence in the same order.

use super::{ScrubTarget, TagGuard};

/// A word of a dying value: `path[0]` is a byte offset into the value itself, every later entry
/// a byte offset into the payload of the `Own` box whose handle the path before it names.
pub type ScrubPath = Vec<u32>;

/// A condition a [`ScrubOp::RuntimeScrub`] needs; guards are checked in order, each only once
/// the earlier ones hold (a tag inside a box is read only from a live box).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScrubGuard {
    /// The `Own` handle at the path is live (non-zero).
    Live(ScrubPath),
    /// The `bytes`-wide choice tag at `at` currently holds variant `tag`.
    Tag { at: ScrubPath, bytes: u32, tag: i64 },
}

/// One backend step of a secret `Drop`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScrubOp {
    /// Call the `void (i64)` runtime `symbol` on the handle at `at` when every guard holds.
    RuntimeScrub { symbol: &'static str, at: ScrubPath, guards: Vec<ScrubGuard> },
    /// The ordinary release of every `Own` box the value owns.
    OwnDrop,
    /// Volatile-zero `bytes` bytes at byte `offset` of the value (`align` = that address's alignment).
    VolatileZero { offset: u32, bytes: u32, align: u32 },
}

/// The flat, ordered steps of one secret `Drop` (see the module docs).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ScrubOpPlan {
    pub ops: Vec<ScrubOp>,
}

impl ScrubOpPlan {
    // @sace-calls runtime_ops
    /// The steps of `target` for a value that does (`own_drop`) or does not own `Own` boxes.
    #[must_use]
    pub fn new(target: &ScrubTarget, own_drop: bool) -> Self {
        let mut ops = Vec::new();
        runtime_ops(target, &[], 0, &[], &mut ops);
        if own_drop {
            ops.push(ScrubOp::OwnDrop);
        }
        // `Own` handle slots are zeroed by the release itself.
        let zero = |offset: u32, target: &ScrubTarget| match target {
            ScrubTarget::StackBytes { bytes, align } => Some(ScrubOp::VolatileZero { offset, bytes: *bytes, align: *align }),
            ScrubTarget::HandleBuffer { .. } => Some(ScrubOp::VolatileZero { offset, bytes: 8, align: 8 }),
            ScrubTarget::OwnBox { .. } | ScrubTarget::AggregateFields(_) => None,
        };
        match target {
            ScrubTarget::AggregateFields(fields) => ops.extend(fields.iter().filter_map(|f| zero(f.offset, &f.target))),
            target => ops.extend(zero(0, target)),
        }
        Self { ops }
    }

    // @sace-calls new
    /// Only the phase-3 zeroing steps of `target`: the scrub of a dead *copy* whose buffers and
    /// boxes live on elsewhere (a returned local, a staging buffer, an overwritten slot).
    #[must_use]
    pub fn zeroing(target: &ScrubTarget) -> Self {
        let mut plan = Self::new(target, false);
        plan.ops.retain(|op| matches!(op, ScrubOp::VolatileZero { .. }));
        plan
    }

    /// `true` if some step calls the SAL heap runtime (phase 1).
    #[must_use]
    pub fn calls_runtime(&self) -> bool {
        self.ops.iter().any(|op| matches!(op, ScrubOp::RuntimeScrub { .. }))
    }

    /// `true` if some step zeroes storage of the dead value (phase 3).
    #[must_use]
    pub fn zeroes_storage(&self) -> bool {
        self.ops.iter().any(|op| matches!(op, ScrubOp::VolatileZero { .. }))
    }
}

/// `prefix` followed by `offset`.
fn scrub_path(prefix: &[u32], offset: u32) -> ScrubPath {
    prefix.iter().copied().chain([offset]).collect()
}

// @sace-calls scrub_path
// @sace-calls runtime_ops
// @sace-calls scrub_symbol
/// Phase-1 steps of `target` for a value at byte `off` of the box payload named by `prefix`
/// (the value itself when `prefix` is empty), under `guards`.
fn runtime_ops(target: &ScrubTarget, prefix: &[u32], off: u32, guards: &[ScrubGuard], out: &mut Vec<ScrubOp>) {
    match target {
        ScrubTarget::StackBytes { .. } => {}
        ScrubTarget::HandleBuffer { kind } => {
            out.push(ScrubOp::RuntimeScrub { symbol: kind.scrub_symbol(), at: scrub_path(prefix, off), guards: guards.to_vec() });
        }
        ScrubTarget::OwnBox { payload } => {
            let at = scrub_path(prefix, off);
            let live: Vec<ScrubGuard> = guards.iter().cloned().chain([ScrubGuard::Live(at.clone())]).collect();
            runtime_ops(payload, &at, 0, &live, out);
            out.push(ScrubOp::RuntimeScrub { symbol: "sal_rt_own_scrub", at, guards: guards.to_vec() });
        }
        ScrubTarget::AggregateFields(fields) => {
            for f in fields {
                let tag = |g: &TagGuard| ScrubGuard::Tag { at: scrub_path(prefix, off.saturating_add(g.tag_offset)), bytes: g.tag_bytes, tag: g.tag };
                let inner: Vec<ScrubGuard> = guards.iter().cloned().chain(f.guards.iter().map(tag)).collect();
                runtime_ops(&f.target, prefix, off.saturating_add(f.offset), &inner, out);
            }
        }
    }
}
