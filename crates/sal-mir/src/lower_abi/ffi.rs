//! [`FfiCallPlan`]: the marshaling of one foreign `extern function` call under the SAL 1.1.4
//! Track D3 C ABI of [`crate::mir::ffi_abi`], computed once for every backend:
//!
//! * scalars travel by value (`Bool` as a 0 / 1 `int64_t`); plain records, fixed arrays and
//!   payload-free choices pass by address (`const T *`, or `T *` for `edit`, which also covers
//!   `edit` scalars);
//! * a `read` `Slice<T>` passes `(base, len)` of an array-backed view (a `List`-backed view has
//!   no contiguous C storage and traps with `TRAP_BOUNDS`); a `StrSlice` passes
//!   `(sal_rt_str_data(handle) + start, len)`;
//! * an aggregate result goes through a trailing `R *sret` of a `void` call, and an `Option<T>` /
//!   `Result<T, E>` result is an `int32_t` status (`0` = `Some` / `Ok`) plus a trailing `T *out`;
//! * a foreign `Bool` result may be any non-zero word for `true` and is canonicalized to 0 / 1;
//! * every choice tag foreign code writes into SAL storage (an `sret` / `out` result or an `edit`
//!   argument, through records and arrays) is checked by [`ffi_value_checks`]: a tag outside
//!   `0..variants` traps with `TRAP_CAST` before a `match` could index past its arms.

use crate::mir::ffi_abi::{FfiParam, FfiRet, FfiStatus, ffi_param, ffi_ret};
use crate::mir::{MirExtern, MirModule, MirParam, MirType};
use sal_core::ast::ParamMode;

/// One C argument (or `(ptr, len)` pair) of a foreign call, in C parameter order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiArgStep {
    /// A scalar by value at its own C type.
    Scalar(MirType),
    /// A SAL `Bool` (already a 0 / 1 register word) as an `int64_t`.
    BoolToI64,
    /// `const T *` to `read` / `take` SAL storage.
    ReadRecordPtr,
    /// `T *` to `edit` SAL storage (aggregate or scalar), written back after the call.
    EditRecordPtr,
    /// `(const T *base, int64_t len)` of an array-backed `Slice<T>` view.
    SlicePtrLen,
    /// `(const char *data + start, int64_t len)` of a `StrSlice` view.
    StrSlicePtrLen,
    /// Trailing `R *sret` the callee writes the aggregate result through.
    SretPtr,
    /// Trailing `T *out` the callee writes the `Some` / `Ok` payload through.
    OutPtr,
}

impl FfiArgStep {
    /// `true` for a view expanded into two C parameters `(ptr, len)`.
    #[must_use]
    pub const fn is_ptr_len(&self) -> bool {
        matches!(self, Self::SlicePtrLen | Self::StrSlicePtrLen)
    }
}

/// How the C result becomes the SAL result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiRetStep {
    /// C `void` (a `Unit` result).
    Void,
    /// One scalar C result used as is.
    DirectScalar,
    /// An `int64_t` result canonicalized to 0 / 1 (`!= 0`).
    CanonicalizeBool,
    /// C `void`: the aggregate was written through the trailing [`FfiArgStep::SretPtr`].
    FromSret,
    /// `int32_t` status of an `Option<T>`: `0` stores the `Some` tag (payload through
    /// [`FfiArgStep::OutPtr`]), anything else a zeroed `None`.
    StatusOption(FfiStatus),
    /// `int32_t` status of a `Result<T, E>`: `0` stores `Ok`, anything else a zeroed `Err`
    /// holding the sign-extended status as its error code.
    StatusResult(FfiStatus),
}

impl FfiRetStep {
    /// The status shape of an `Option` / `Result` result.
    #[must_use]
    pub const fn status(&self) -> Option<&FfiStatus> {
        match self {
            Self::StatusOption(s) | Self::StatusResult(s) => Some(s),
            _ => None,
        }
    }
}

/// The whole C-ABI marshaling of one foreign extern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FfiCallPlan {
    /// Every C parameter step: one per SAL parameter (in order), then a trailing pointer.
    pub params: Vec<FfiArgStep>,
    pub ret: FfiRetStep,
}

// @sace-calls ffi_param
/// The C argument step of the foreign parameter `p`.
#[must_use]
pub fn ffi_arg_step(p: &MirParam) -> FfiArgStep {
    match ffi_param(p) {
        FfiParam::Parts if p.ty == MirType::StrSlice => FfiArgStep::StrSlicePtrLen,
        FfiParam::Parts => FfiArgStep::SlicePtrLen,
        FfiParam::Pointer if p.mode == ParamMode::Edit => FfiArgStep::EditRecordPtr,
        FfiParam::Pointer => FfiArgStep::ReadRecordPtr,
        FfiParam::Value if p.ty == MirType::Bool => FfiArgStep::BoolToI64,
        FfiParam::Value => FfiArgStep::Scalar(p.ty.clone()),
    }
}

// @sace-calls ffi_ret
/// The result step of a foreign extern returning `ret` in `m`.
#[must_use]
pub fn ffi_ret_step(m: &MirModule, ret: &MirType) -> FfiRetStep {
    match ffi_ret(m, ret) {
        FfiRet::Void => FfiRetStep::Void,
        FfiRet::Value if *ret == MirType::Bool => FfiRetStep::CanonicalizeBool,
        FfiRet::Value => FfiRetStep::DirectScalar,
        FfiRet::Sret => FfiRetStep::FromSret,
        FfiRet::Status(s) if s.code.is_some() => FfiRetStep::StatusResult(s),
        FfiRet::Status(s) => FfiRetStep::StatusOption(s),
    }
}

// @sace-calls ffi_arg_step
// @sace-calls ffi_ret_step
/// The C-ABI plan of the foreign extern `ext` of `m`.
#[must_use]
pub fn ffi_call_plan(m: &MirModule, ext: &MirExtern) -> FfiCallPlan {
    let ret = ffi_ret_step(m, &ext.ret);
    let trailing = match ret {
        FfiRetStep::FromSret => Some(FfiArgStep::SretPtr),
        FfiRetStep::StatusOption(_) | FfiRetStep::StatusResult(_) => Some(FfiArgStep::OutPtr),
        FfiRetStep::Void | FfiRetStep::DirectScalar | FfiRetStep::CanonicalizeBool => None,
    };
    FfiCallPlan { params: ext.params.iter().map(ffi_arg_step).chain(trailing).collect(), ret }
}

/// One check of a value foreign code wrote into SAL storage, at a byte offset from its address.
/// A choice is the only C-ABI-safe value with invalid bit patterns (a `Bool` byte is
/// canonicalized by every load).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiCheck {
    /// Trap with `TRAP_CAST` unless the tag of the choice `ty` at `offset` is `< variants`.
    Tag { offset: u32, ty: MirType, variants: u64 },
    /// Run `each` on the `len` elements `stride` bytes apart starting at `offset`.
    Array { offset: u32, len: u64, stride: u32, each: Vec<FfiCheck> },
}

/// Nesting bound of [`push_value_checks`] (plain C values are acyclic by value).
const MAX_CHECK_DEPTH: usize = 32;

// @sace-calls push_value_checks
/// The checks of a `ty` value written by foreign code: empty (no code at all) unless `ty`
/// holds a choice.
#[must_use]
pub fn ffi_value_checks(m: &MirModule, ty: &MirType) -> Vec<FfiCheck> {
    let mut out = Vec::new();
    push_value_checks(m, ty, 0, 0, &mut out);
    out
}

/// Append the checks of a `ty` value at `offset` (record fields flattened, arrays looped).
fn push_value_checks(m: &MirModule, ty: &MirType, offset: u32, depth: usize, out: &mut Vec<FfiCheck>) {
    if depth > MAX_CHECK_DEPTH {
        return;
    }
    match ty {
        MirType::Choice(name) => {
            if let Some(c) = m.choices.get(name) {
                out.push(FfiCheck::Tag { offset, ty: ty.clone(), variants: u64::try_from(c.variants.len()).unwrap_or(u64::MAX) });
            }
        }
        MirType::Record(name) => {
            for f in m.records.get(name).map_or(&[][..], |r| &r.fields) {
                push_value_checks(m, &f.ty, offset.saturating_add(f.offset), depth + 1, out);
            }
        }
        MirType::Array(elem, len) => {
            let mut each = Vec::new();
            push_value_checks(m, elem, 0, depth + 1, &mut each);
            if !each.is_empty() && *len > 0 {
                let len = u64::try_from(*len).unwrap_or(u64::MAX);
                out.push(FfiCheck::Array { offset, len, stride: m.size_of(elem), each });
            }
        }
        _ => {}
    }
}
