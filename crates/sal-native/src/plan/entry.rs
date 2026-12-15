#![forbid(unsafe_code)]
//! Shared checked-export entry plan for Cranelift AOT, LLVM IR, and WebAssembly 1.0.
//!
//! Computes whether an export needs a hostile-caller guard wrapper, the ordered list of
//! foreign byte spans to validate (slice descriptors before their buffers), the `StrSlice`
//! parameters to range-check, and every `(i, j)` pair that must not overlap because at
//! least one side is writable. Each backend emits its own native instructions from this plan.

use sal_core::ast::ParamMode;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirFunction, MirModule, MirType};

/// Target ABI rules for checked export entry wrappers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntryTarget {
    /// Native C ABI (Cranelift AOT and LLVM): aggregates and `edit` params pass by pointer;
    /// `StrSlice` descriptors are validated alongside `Slice`.
    Native,
    /// WebAssembly 1.0 linear-memory ABI: `Int128`/`UInt128` also live in memory (`sret`
    /// determined by `RetShape::Sret`); `StrSlice` is unsupported.
    Wasm { sret: bool },
}

impl EntryTarget {
    fn by_addr(self, mode: ParamMode, ty: &MirType) -> bool {
        match self {
            Self::Native => native_by_pointer(mode, ty),
            Self::Wasm { .. } => {
                mode == ParamMode::Edit
                    || matches!(
                        ty,
                        MirType::Record(_)
                            | MirType::Choice(_)
                            | MirType::Array(..)
                            | MirType::Slice(_)
                            | MirType::Int(IntWidth::Int128 | IntWidth::UInt128)
                    )
            }
        }
    }

    fn has_sret(self, f: &MirFunction) -> bool {
        match self {
            Self::Native => f.ret.is_aggregate(),
            Self::Wasm { sret } => sret,
        }
    }

    const fn check_str_slices(self) -> bool {
        matches!(self, Self::Native)
    }
}

/// Which parameter or return pointer a foreign span originates from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntryAddr {
    Param(usize),
    Sret,
}

/// One foreign byte range validated on entry to a checked export.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntrySpan {
    /// Non-null (native) / in-memory fixed object `[addr, addr + size)`.
    Fixed { at: EntryAddr, size: u32, edit: bool },
    /// Slice view `{ base, len, list }` at `param` with element stride `stride`.
    Slice { param: usize, stride: u32, edit: bool },
}

impl EntrySpan {
    #[must_use]
    pub(crate) const fn is_edit(self) -> bool {
        match self {
            Self::Fixed { edit, .. } | Self::Slice { edit, .. } => edit,
        }
    }
}

/// Complete validation and anti-aliasing plan for one exported function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct EntryGuardPlan {
    pub spans: Vec<EntrySpan>,
    /// Parameter indices of `StrSlice` arguments whose `(start, len)` words must be checked.
    pub strings: Vec<usize>,
    /// Index pairs `(i, j)` into [`Self::spans`] (`j < i`) where `spans[i]` or `spans[j]` is
    /// writable and the two spans must be disjoint.
    pub overlaps: Vec<(usize, usize)>,
}

/// `true` if parameter `(mode, ty)` is passed by address in the native C ABI (`edit` or aggregate).
#[must_use]
pub(crate) fn native_by_pointer(mode: ParamMode, ty: &MirType) -> bool {
    mode == ParamMode::Edit || ty.is_aggregate()
}

// @sace-calls by_addr
// @sace-calls has_sret
// @sace-calls check_str_slices
/// `true` if an exported `f` needs a checked entry wrapper: either a writable by-address
/// argument among two or more spans, or any slice/string view parameter.
#[must_use]
pub(crate) fn entry_needs_checks(f: &MirFunction, target: EntryTarget) -> bool {
    let mut writable = target.has_sret(f);
    let mut spans = usize::from(writable);
    for p in f.params.iter().filter(|p| target.by_addr(p.mode, &p.ty)) {
        writable |= p.mode == ParamMode::Edit;
        spans += 1 + usize::from(matches!(p.ty, MirType::Slice(_)));
    }
    let has_view = f.params.iter().any(|p| {
        matches!(p.ty, MirType::Slice(_)) || (target.check_str_slices() && p.ty == MirType::StrSlice)
    });
    (writable && spans >= 2) || has_view
}

// @sace-calls by_addr
// @sace-calls has_sret
// @sace-calls check_str_slices
// @sace-calls is_edit
/// Build the ordered span validations, `StrSlice` checks, and overlap pairs for `f`.
#[must_use]
pub(crate) fn entry_guard_plan(mir: &MirModule, f: &MirFunction, target: EntryTarget) -> EntryGuardPlan {
    let mut spans = Vec::new();
    let mut strings = Vec::new();
    for (idx, p) in f.params.iter().enumerate().filter(|(_, p)| target.by_addr(p.mode, &p.ty)) {
        let edit = p.mode == ParamMode::Edit;
        let size = mir.size_of(&p.ty);
        if let MirType::Slice(elem) = &p.ty {
            // Validate the descriptor address before loading any of its words.
            spans.push(EntrySpan::Fixed { at: EntryAddr::Param(idx), size, edit: false });
            spans.push(EntrySpan::Slice { param: idx, stride: mir.size_of(elem), edit });
        } else {
            spans.push(EntrySpan::Fixed { at: EntryAddr::Param(idx), size, edit });
            if target.check_str_slices() && p.ty == MirType::StrSlice {
                strings.push(idx);
            }
        }
    }
    if target.has_sret(f) {
        spans.push(EntrySpan::Fixed { at: EntryAddr::Sret, size: mir.size_of(&f.ret), edit: true });
    }
    let mut overlaps = Vec::new();
    for (i, a) in spans.iter().enumerate() {
        for (j, b) in spans[..i].iter().enumerate() {
            if a.is_edit() || b.is_edit() {
                overlaps.push((i, j));
            }
        }
    }
    EntryGuardPlan { spans, strings, overlaps }
}
