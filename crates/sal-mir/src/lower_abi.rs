//! Backend-neutral lowering plans shared by the LLVM and Cranelift (JIT / AOT) backends.
//!
//! Every decision about *what* a lowering does is made once here, over `SAL-MIR` types only;
//! each backend just translates the plan into its own instructions, so the two can never drift:
//!
//! * [`words`]: `SAL-7` multi-word container ops (locked contract:
//!   `docs/design/SAL_1_1_4_CONTAINERS.md`, [`crate::mir::container_layout`]): the `*_words`
//!   target, constructor words, which arguments are staged into canonical slot buffers (and how
//!   each value packs: one `memcpy` when padding-free, else field / element / active-variant
//!   steps), the `ChildKind` table of a write, and how a read unpacks its out buffer.
//! * [`ffi`]: the C ABI of a foreign `extern function` (built on [`crate::mir::ffi_abi`]): the
//!   marshaled C argument steps (scalars, record pointers, `(ptr, len)` views, trailing `sret` /
//!   `out` pointers) and the decode step of the result.
//!
//! The type predicates below are the shared facts both plans are built from.

pub mod ffi;
pub mod words;

#[cfg(test)]
mod tests;

pub use ffi::{FfiArgStep, FfiCallPlan, FfiCheck, FfiRetStep, ffi_call_plan, ffi_value_checks};
pub use words::{ChildKindPlan, KindStep, KindWalk, PackPlan, PackStep, ReadPlan, StagePlan, Unpack, WordsArg, WordsNew, WordsOpPlan, WordsRet, words_op_plan};

use crate::mir::container_layout::ChildKind;
use crate::mir::{MirModule, MirType};

/// `true` if a value of `ty` holds an owned `List` / `Map` / `Set` / `Queue` child handle in
/// some word of some variant.
#[must_use]
pub fn abi_holds_child(mir: &MirModule, ty: &MirType) -> bool {
    match ty {
        MirType::Container(..) => ChildKind::of(ty) != ChildKind::Plain,
        MirType::Array(elem, _) => abi_holds_child(mir, elem),
        MirType::Record(n) => mir.records.get(n).is_some_and(|r| r.fields.iter().any(|f| abi_holds_child(mir, &f.ty))),
        MirType::Choice(n) => mir.choices.get(n).is_some_and(|c| c.variants.iter().flat_map(|v| &v.fields).any(|f| abi_holds_child(mir, &f.ty))),
        _ => false,
    }
}

// @sace-calls abi_holds_child
/// Fill the compile-time `ChildKind` bytes of a `ty` value whose first byte is `offset`;
/// `false` if they depend on a choice's active variant (a runtime walk is needed).
#[must_use]
pub fn abi_static_kinds(mir: &MirModule, ty: &MirType, offset: u32, kinds: &mut [u8]) -> bool {
    match ty {
        MirType::Container(..) => {
            if let Some(k) = usize::try_from(offset / 8).ok().and_then(|w| kinds.get_mut(w)) {
                *k = ChildKind::of(ty) as u8;
            }
            true
        }
        MirType::Record(n) => mir.records.get(n).into_iter().flat_map(|r| &r.fields).all(|f| abi_static_kinds(mir, &f.ty, offset + f.offset, kinds)),
        MirType::Array(elem, len) if abi_holds_child(mir, elem) => {
            let stride = mir.size_of(elem);
            (0..u32::try_from(*len).unwrap_or(u32::MAX)).all(|i| abi_static_kinds(mir, elem, offset + i * stride, kinds))
        }
        MirType::Choice(_) => !abi_holds_child(mir, ty),
        _ => true,
    }
}

/// `true` if the in-memory image of `ty` is already canonical: every byte belongs to an
/// integer, float or handle leaf (no padding, `Bool`, `Unit` or choice), so one copy packs it.
#[must_use]
pub fn abi_dense(mir: &MirModule, ty: &MirType) -> bool {
    match ty {
        MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::String | MirType::Bytes | MirType::Handle
        | MirType::Container(..) => true,
        MirType::Array(elem, _) => abi_dense(mir, elem),
        MirType::Record(n) => mir.records.get(n).is_some_and(|r| {
            let mut fields: Vec<_> = r.fields.iter().collect();
            fields.sort_by_key(|f| f.offset);
            let mut end = 0_u32;
            fields.iter().all(|f| {
                let ok = f.offset == end && abi_dense(mir, &f.ty);
                end = f.offset + mir.size_of(&f.ty);
                ok
            }) && end == r.size
        }),
        _ => false,
    }
}
