//! SAL 1.1.4 Track D3: the C ABI of a foreign `extern function`, i.e. one whose C symbol is
//! not an exported [`crate::rt_manifest`] runtime symbol (those keep their word-based runtime
//! ABI; a `sal_rt_*` prefix alone does not make an extern a runtime call). The LLVM and
//! Cranelift backends and the C11 `--header` emitter all read it here, so every prototype and
//! every call site agree:
//!
//! * scalars travel by value (`Bool` as a 0 / 1 `int64_t`); a `Unit` result is `void`;
//! * plain records, fixed arrays and payload-free choices pass by address (`const T *` for
//!   `read` / `take`, `T *` for `edit`); an `edit` scalar passes `T *`;
//! * a `read` `Slice<T>` / `StrSlice` expands into two C parameters `(const T *ptr, int64_t len)`;
//! * an `Option<T>` / `Result<T, E>` result is an `int32_t` status (`0` = `Some` / `Ok`, any
//!   other value = `None` / the `Err` code) plus a trailing `T *out`;
//! * every other aggregate result is written through a trailing `R *sret` (C result `void`).

use super::{MirChoiceOrigin, MirField, MirModule, MirParam, MirType, extern_symbol};
use sal_core::ast::ParamMode;

// @sace-calls rt_symbol
/// `true` for an extern that follows this module's C ABI: anything but an exact `RT_MANIFEST`
/// runtime symbol (a made-up `sal_rt_evil` is foreign; `sal_core` reserves the prefix).
#[must_use]
pub fn is_foreign_extern(name: &str) -> bool {
    crate::rt_manifest::rt_symbol(extern_symbol(name)).is_none()
}

/// How one foreign parameter crosses the C boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FfiParam {
    /// One scalar C argument.
    Value,
    /// One pointer to SAL storage (`const T *` unless `edit`).
    Pointer,
    /// A view expanded into `(const T *ptr, int64_t len)`.
    Parts,
}

/// The [`FfiParam`] passing of `p`.
#[must_use]
pub fn ffi_param(p: &MirParam) -> FfiParam {
    match &p.ty {
        MirType::Slice(_) | MirType::StrSlice if p.mode != ParamMode::Edit => FfiParam::Parts,
        ty if p.mode == ParamMode::Edit || ty.is_aggregate() => FfiParam::Pointer,
        _ => FfiParam::Value,
    }
}

/// The status-plus-out-pointer shape of an `Option<T>` / `Result<T, E>` result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FfiStatus {
    /// Tag stored for status `0` (`Some` / `Ok`).
    pub ok_tag: i64,
    /// Tag stored for any other status (`None` / `Err`).
    pub fail_tag: i64,
    /// The payload slot the trailing `T *out` points at (`Some.value` / `Ok.value`).
    pub out: MirField,
    /// `Err.error`, which receives the nonzero status (`None` for an `Option`).
    pub code: Option<MirField>,
}

/// How a foreign result crosses the C boundary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FfiRet {
    /// C `void` (a `Unit` result).
    Void,
    /// One scalar C result.
    Value,
    /// C `void`; the aggregate is written through a trailing `R *sret`.
    Sret,
    /// `int32_t` status plus a trailing `T *out`.
    Status(FfiStatus),
}

// @sace-calls ffi_status
/// The [`FfiRet`] passing of a foreign result of type `ret` in `m`.
#[must_use]
pub fn ffi_ret(m: &MirModule, ret: &MirType) -> FfiRet {
    match ret {
        MirType::Unit => FfiRet::Void,
        MirType::Choice(name) => ffi_status(m, name).map_or(FfiRet::Sret, FfiRet::Status),
        ty if ty.is_aggregate() => FfiRet::Sret,
        _ => FfiRet::Value,
    }
}

/// The status shape of choice `name` when it is a built-in `Option` / `Result` instance (its
/// typed [`MirChoiceOrigin`]: a user choice spelled `__sal_opt_*` is an ordinary aggregate).
fn ffi_status(m: &MirModule, name: &str) -> Option<FfiStatus> {
    let choice = m.choices.get(name)?;
    let (ok, fail) = match choice.origin {
        MirChoiceOrigin::Option => ("Some", "None"),
        MirChoiceOrigin::Result => ("Ok", "Err"),
        MirChoiceOrigin::User | MirChoiceOrigin::ClosureFamily => return None,
    };
    let variant = |want: &str| choice.variants.iter().find(|v| v.name.rsplit("__").next() == Some(want));
    let (okv, failv) = (variant(ok)?, variant(fail)?);
    Some(FfiStatus { ok_tag: okv.tag, fail_tag: failv.tag, out: okv.fields.first()?.clone(), code: failv.fields.first().cloned() })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn param(ty: MirType, mode: ParamMode) -> MirParam {
        MirParam { name: "p".into(), ty, mode }
    }

    #[test]
    fn foreign_names_and_param_passing() {
        assert!(is_foreign_extern("ffi::puts") && !is_foreign_extern("sal_rt_list_get") && !is_foreign_extern("rt::sal_rt_hash_mix"));
        assert!(is_foreign_extern("sal_rt_evil") && is_foreign_extern("sal_rt_"));
        assert_eq!(ffi_param(&param(MirType::Slice(Box::new(MirType::Float64)), ParamMode::Read)), FfiParam::Parts);
        assert_eq!(ffi_param(&param(MirType::StrSlice, ParamMode::Read)), FfiParam::Parts);
        assert_eq!(ffi_param(&param(MirType::Record("R".into()), ParamMode::Read)), FfiParam::Pointer);
        assert_eq!(ffi_param(&param(MirType::Bool, ParamMode::Edit)), FfiParam::Pointer);
        assert_eq!(ffi_param(&param(MirType::Bool, ParamMode::Read)), FfiParam::Value);
    }

    #[test]
    fn results_map_to_void_value_sret() {
        let m = MirModule::default();
        assert_eq!(ffi_ret(&m, &MirType::Unit), FfiRet::Void);
        assert_eq!(ffi_ret(&m, &MirType::Float32), FfiRet::Value);
        assert_eq!(ffi_ret(&m, &MirType::Record("R".into())), FfiRet::Sret);
        assert_eq!(ffi_ret(&m, &MirType::Choice("Color".into())), FfiRet::Sret);
    }
}
