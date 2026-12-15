//! SAL 1.1.4 Track D3: native `--header` selection and `extern` prototypes. A foreign `extern`
//! function gets the exact C ABI the LLVM and Cranelift objects call ([`sal_mir::mir::ffi_abi`]):
//!
//! * scalars by value (`Bool` as a 0 / 1 `int64_t`), a `Unit` result is `void`;
//! * plain records / arrays as `const T *` (`read`) or `T *` (`edit`), `edit` scalars as `T *`;
//! * a `Slice<T>` / `StrSlice` as `(const T *name, int64_t name_len)` (an array element type
//!   `Array<E, N>` as `const E (*name)[N]`);
//! * an `Option<T>` / `Result<T, E>` result as `int32_t` (`0` = `Some` / `Ok`, otherwise `None`
//!   or the `Err` code) with a trailing `T *sal_out`;
//! * any other aggregate result as `void` with a trailing `R *sal_sret`.
//!
//! Standalone C (`sal emit c`, no `--header`) declares a foreign extern with that same
//! prototype and calls it only through a `static` shim `sal_ffi_<name>` ([`emit_shim`]) taking
//! the C emitter's own convention: it widens `Bool` arguments, passes `read` / `take` choices and
//! records by address and `Slice<T>` views as `(base, len)`, zeroes the `sret` / `out` slot,
//! builds the `Option` / `Result` from the status (`Err` holds the sign-extended status), and
//! range-checks every choice tag foreign code wrote into SAL storage (result, `out` payload,
//! `edit` argument; fault code 3, as `TRAP_CAST` on LLVM and Cranelift) and canonicalizes every
//! `Bool` byte before SAL reads it. Choices then use the header's fixed-width tag storage
//! (`native_tags`), so records holding them share its layout.

use super::super::{EmitError, unsupported};
use super::c_fn::param_list;
use super::c_ops::{TARGET, c_decl, c_ident, c_local, c_name, c_type, c_zero, trap};
use super::c_runtime::CUses;
use super::{HASH_EXTERNS, signature};
use sal_core::ast::ParamMode;
use sal_mir::mir::ffi_abi::{FfiParam, FfiRet, FfiStatus, ffi_param, ffi_ret, is_foreign_extern};
use sal_mir::mir::{MirExtern, MirModule, MirType, extern_symbol};
use std::fmt::Write as _;

/// Nesting bound of [`fix_value`] (plain C values are acyclic by value).
const MAX_FIX_DEPTH: usize = 32;

// @sace-calls is_foreign_extern
/// `true` for an extern standalone C reaches through its `sal_ffi_` shim (every foreign extern
/// but the natively defined structural-hash helpers).
pub(super) fn is_shimmed(name: &str) -> bool {
    is_foreign_extern(name) && !HASH_EXTERNS.contains(&name)
}

// @sace-calls c_ident
// @sace-calls extern_symbol
/// C name of the standalone shim of extern `name`.
pub(super) fn shim_name(name: &str) -> String {
    format!("sal_ffi_{}", c_ident(extern_symbol(name)))
}

// @sace-calls is_foreign_extern
/// Whether a `--header` targets the native object rather than standalone C: mutable or aggregate
/// views need its calling convention, and a foreign extern (D3) is implemented against, and
/// linked with, that object. One convention then holds across all the header's prototypes.
pub(super) fn needs_native_header(mir: &MirModule) -> bool {
    let mut native = mir.functions.iter().flat_map(|f| &f.params)
        .chain(mir.externs.iter().flat_map(|e| &e.params))
        .any(|p| matches!(&p.ty, MirType::Slice(elem) if p.mode == sal_core::ast::ParamMode::Edit || elem.is_aggregate()))
        || mir.externs.iter().any(|e| is_foreign_extern(&e.name));
    if !native {
        // A temporary asEditSlice can be written without a slice parameter.
        use super::super::mir_common::{MirNode, walk_module};
        walk_module(mir, &mut |node| {
            native |= matches!(node, MirNode::Stmt(sal_mir::mir::MirStmt::ArraySet { place, .. })
                if matches!(place.ty, MirType::Slice(_)));
        });
    }
    native
}

// @sace-calls c_ffi_signature
// @sace-calls is_foreign_extern
// @sace-calls is_shimmed
// @sace-calls emit_shim
// @sace-calls signature
// @sace-calls c_ident
// @sace-calls extern_symbol
/// Every non-hash extern's `extern` prototype, sorted by name: a foreign extern in a native
/// header gets its D3 C ABI, everything else the native object's internal convention.
pub(super) fn emit_extern_prototypes(mir: &MirModule, uses: &mut CUses, body: &mut String) -> Result<(), EmitError> {
    let mut externs: Vec<_> = mir.externs.iter().filter(|e| !HASH_EXTERNS.contains(&e.name.as_str())).collect();
    externs.sort_by(|a, b| a.name.cmp(&b.name));
    for e in externs {
        if !uses.native_header && is_shimmed(&e.name) {
            emit_shim(mir, e, uses, body)?;
            continue;
        }
        let (ret, params) = if uses.native_header && is_foreign_extern(&e.name) {
            c_ffi_signature(mir, e, uses)?
        } else {
            signature(&e.params, &e.ret, true, uses)?
        };
        let _ = writeln!(body, "extern {ret} {}({params});\n", c_ident(extern_symbol(&e.name)));
    }
    Ok(())
}

/// `T *name` (or `T (*name)[N]` for an array `T`) of a trailing out-pointer or view base.
fn c_out_decl(ty: &MirType, name: &str, uses: &mut CUses) -> Result<String, EmitError> {
    let target = if matches!(ty, MirType::Array(..)) { format!("(*{name})") } else { format!("*{name}") };
    c_decl(ty, &target, uses)
}

// @sace-calls ffi_param
// @sace-calls ffi_ret
// @sace-calls param_list
// @sace-calls c_out_decl
/// `(result type, parameter list)` of the foreign extern `e` in a native `--header`.
fn c_ffi_signature(mir: &MirModule, e: &MirExtern, uses: &mut CUses) -> Result<(String, String), EmitError> {
    let mut parts = Vec::with_capacity(e.params.len() + 1);
    for p in &e.params {
        if ffi_param(p) != FfiParam::Parts {
            parts.push(param_list(std::slice::from_ref(p), uses)?);
            continue;
        }
        let name = c_local(&p.name);
        let base = match &p.ty {
            MirType::Slice(elem) => c_out_decl(elem, &name, uses)?,
            _ => format!("uint8_t *{name}"),
        };
        parts.push(format!("const {base}, int64_t {name}_len"));
    }
    let ret = match ffi_ret(mir, &e.ret) {
        FfiRet::Void => "void".to_string(),
        FfiRet::Value if e.ret == MirType::Bool => "int64_t".to_string(),
        FfiRet::Value => c_type(&e.ret, uses)?,
        FfiRet::Sret => {
            parts.push(c_out_decl(&e.ret, "sal_sret", uses)?);
            "void".to_string()
        }
        FfiRet::Status(status) => {
            parts.push(c_out_decl(&status.out.ty, "sal_out", uses)?);
            "int32_t".to_string()
        }
    };
    let params = if parts.is_empty() { "void".to_string() } else { parts.join(", ") };
    Ok((ret, params))
}

// @sace-calls fix_value
// @sace-calls c_ident
/// Statements range-checking every choice tag (`trap` unless `tag < variants`) and canonicalizing
/// every `Bool` byte of the `ty` value at lvalue `lv`, which foreign code wrote.
fn fix_value(m: &MirModule, ty: &MirType, lv: &str, trap: &str, depth: usize, out: &mut String) -> Result<(), EmitError> {
    if depth > MAX_FIX_DEPTH {
        return Err(unsupported(TARGET, "extern value nested deeper than 32 levels"));
    }
    match ty {
        MirType::Bool => {
            let _ = write!(out, " {{ unsigned char sal_b; memcpy(&sal_b, &{lv}, 1); {lv} = sal_b != 0; }}");
        }
        MirType::Choice(name) => {
            let c = m.choices.get(name).ok_or_else(|| unsupported(TARGET, format!("unknown choice `{name}`")))?;
            if c.variants.iter().any(|v| !v.fields.is_empty()) {
                return Err(unsupported(TARGET, format!("payload choice `{name}` written by a foreign extern")));
            }
            let _ = write!(out, " if ((uint64_t){lv} >= {}u) {{ {trap} }}", c.variants.len());
        }
        MirType::Record(name) => {
            for f in m.records.get(name).map_or(&[][..], |r| &r.fields) {
                fix_value(m, &f.ty, &format!("{lv}.{}", c_ident(&f.name)), trap, depth + 1, out)?;
            }
        }
        MirType::Array(elem, len) => {
            let (i, mut each) = (format!("sal_i{depth}"), String::new());
            fix_value(m, elem, &format!("{lv}[{i}]"), trap, depth + 1, &mut each)?;
            if !each.is_empty() {
                let _ = write!(out, " for (int64_t {i} = 0; {i} < {len}; {i}++) {{{each} }}");
            }
        }
        _ => {}
    }
    Ok(())
}

// @sace-calls ffi_param
// @sace-calls c_local
// @sace-calls fix_value
/// The C arguments of the foreign call inside the shim of `e` (its parameters arrive in the C
/// emitter's convention), plus the checks of every `edit` argument after the call.
fn shim_args(m: &MirModule, e: &MirExtern, trap: &str) -> Result<(Vec<String>, String), EmitError> {
    let (mut args, mut post) = (Vec::with_capacity(e.params.len() + 1), String::new());
    for p in &e.params {
        let name = c_local(&p.name);
        match (ffi_param(p), &p.ty) {
            (FfiParam::Parts, MirType::Slice(_)) => args.push(format!("{name}.base, {name}.len")),
            (FfiParam::Parts, _) => return Err(unsupported(TARGET, "StrSlice views")),
            (FfiParam::Pointer, MirType::Slice(_)) => {
                return Err(unsupported(TARGET, format!("`edit Slice<T>` argument of extern `{}` (its view ABI is the native object's: link `sal build` output)", e.name)));
            }
            (FfiParam::Pointer, ty) => {
                let by_ref = matches!(ty, MirType::Array(..)) || p.mode == ParamMode::Edit || (p.mode == ParamMode::Read && matches!(ty, MirType::Record(_)));
                args.push(if by_ref { name.clone() } else { format!("&{name}") });
                if p.mode == ParamMode::Edit {
                    let lv = if matches!(ty, MirType::Array(..)) { name } else { format!("(*{name})") };
                    fix_value(m, ty, &lv, trap, 0, &mut post)?;
                }
            }
            (FfiParam::Value, MirType::Bool) => args.push(format!("(int64_t)({name})")),
            (FfiParam::Value, _) => args.push(name),
        }
    }
    Ok((args, post))
}

// @sace-calls c_name
// @sace-calls c_ident
// @sace-calls c_type
// @sace-calls fix_value
/// The shim tail of an `Option` / `Result` result: status `0` stores the checked `sal_o` payload
/// under the `Some` / `Ok` tag, anything else the zeroed `None` / `Err` (holding the status).
fn status_result(m: &MirModule, ret: &MirType, st: &FfiStatus, trap: &str, uses: &mut CUses) -> Result<String, EmitError> {
    let MirType::Choice(name) = ret else { return Err(unsupported(TARGET, "extern status result")) };
    let (cn, c) = (c_name(name), m.choices.get(name).ok_or_else(|| unsupported(TARGET, format!("unknown choice `{name}`")))?);
    let variant = |tag: i64| c.variants.iter().find(|v| v.tag == tag).map(|v| c_name(v.name.rsplit("::").next().unwrap_or(&v.name)));
    let (Some(ok), Some(fail)) = (variant(st.ok_tag), variant(st.fail_tag)) else { return Err(unsupported(TARGET, format!("status variants of `{name}`"))) };
    let mut fix = String::new();
    fix_value(m, &st.out.ty, "sal_o", trap, 0, &mut fix)?;
    let store = if st.out.ty == MirType::Unit { String::new() } else { format!(" memcpy(&sal_r.data.{ok}.{}, &sal_o, sizeof sal_o);", c_ident(&st.out.name)) };
    let code = match &st.code {
        Some(f) if matches!(f.ty, MirType::Int(_)) => format!(" sal_r.data.{fail}.{} = ({})(int64_t)sal_s;", c_ident(&f.name), c_type(&f.ty, uses)?),
        Some(f) => return Err(unsupported(TARGET, format!("`Err` payload `{:?}` of a foreign extern status", f.ty))),
        None => String::new(),
    };
    Ok(format!(
        "    {cn} sal_r; memset(&sal_r, 0, sizeof sal_r);\n    if (sal_s == 0) {{{fix} sal_r.tag = {cn}_TAG_{ok};{store} }} else {{ sal_r.tag = {cn}_TAG_{fail};{code} }}\n    return sal_r;\n"
    ))
}

// @sace-calls c_ffi_signature
// @sace-calls c_ident
// @sace-calls extern_symbol
// @sace-calls shim_name
// @sace-calls param_list
// @sace-calls c_type
// @sace-calls c_zero
// @sace-calls c_decl
// @sace-calls trap
// @sace-calls shim_args
// @sace-calls ffi_ret
// @sace-calls fix_value
// @sace-calls status_result
/// The `--header` prototype of the foreign extern `e` and its standalone `static` shim.
fn emit_shim(m: &MirModule, e: &MirExtern, uses: &mut CUses, body: &mut String) -> Result<(), EmitError> {
    if matches!(e.ret, MirType::Array(..)) {
        return Err(unsupported(TARGET, format!("extern `{}` returning an Array (link `sal build` output instead)", e.name)));
    }
    uses.native_header = true;
    let header_sig = c_ffi_signature(m, e, uses);
    let out_decl = match ffi_ret(m, &e.ret) {
        FfiRet::Status(st) => Some(c_decl(&st.out.ty, "sal_o", uses)),
        _ => None,
    };
    uses.native_header = false;
    let ((cret, cparams), out_decl) = (header_sig?, out_decl.transpose()?);
    let sym = c_ident(extern_symbol(&e.name));
    let _ = writeln!(body, "extern {cret} {sym}({cparams});");
    let (ret, params) = (c_type(&e.ret, uses)?, param_list(&e.params, uses)?);
    let tail = if e.ret == MirType::Unit { String::new() } else { format!(" {}", c_zero(&e.ret, uses)?) };
    let fault = trap(uses, 3, &tail);
    let (mut args, post) = shim_args(m, e, &fault)?;
    uses.uses_memcpy = true;
    let _ = writeln!(body, "static {ret} {}({params}) {{", shim_name(&e.name));
    let call = |args: &[String]| format!("{sym}({})", args.join(", "));
    match ffi_ret(m, &e.ret) {
        FfiRet::Void => {
            let _ = writeln!(body, "    {};{post}", call(&args));
        }
        FfiRet::Value if e.ret == MirType::Bool => {
            let _ = writeln!(body, "    bool sal_r = {} != 0;{post}\n    return sal_r;", call(&args));
        }
        FfiRet::Value => {
            let _ = writeln!(body, "    {ret} sal_r = {};{post}\n    return sal_r;", call(&args));
        }
        FfiRet::Sret => {
            let mut fix = String::new();
            fix_value(m, &e.ret, "sal_r", &fault, 0, &mut fix)?;
            args.push("&sal_r".to_string());
            let _ = writeln!(body, "    {ret} sal_r; memset(&sal_r, 0, sizeof sal_r);\n    {};{post}{fix}\n    return sal_r;", call(&args));
        }
        FfiRet::Status(st) => {
            let decl = out_decl.unwrap_or_default();
            args.push("&sal_o".to_string());
            let _ = writeln!(body, "    {decl}; memset(&sal_o, 0, sizeof sal_o);\n    int32_t sal_s = {};{post}", call(&args));
            body.push_str(&status_result(m, &e.ret, &st, &fault, uses)?);
        }
    }
    body.push_str("}\n\n");
    Ok(())
}
