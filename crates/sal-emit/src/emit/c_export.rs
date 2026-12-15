//! C11 exported entry points (V2 App 4): the ABI a `sal emit c` translation unit exports always
//! equals the one its `--header` declares for the same flags. That is the native object ABI
//! (`sal build`: views by address as `{ ptr, len, list }`, `Bool` / `Unit` results as `int64_t`,
//! aggregate results through a trailing destination pointer) whenever `--abi=native` asks for it
//! or the module needs it (foreign externs, `edit` or aggregate views), else the standalone C ABI.
//! A SAL function whose native and C signatures differ, or that takes a `Slice`, is defined
//! `static` as `sal_impl_<name>` and exported through a wrapper that converts its arguments and
//! guards every hostile view first (trap code 5): a negative length, a `NULL` base with a
//! non-zero length, a byte size past `PTRDIFF_MAX`, and an `edit` view overlapping another view.
//! Every [`MirLinkage::Internal`] function (each compiler-synthesized helper) is always `static`, and no exported
//! function may define a reserved C / libc / compiler-runtime symbol (the AOT objects' rule).

#![forbid(unsafe_code)]

use super::c_fn::param_list;
use super::c_ops::{TARGET, c_local, c_name, c_type, c_zero, trap};
use super::c_runtime::CUses;
use super::super::{EmitError, unsupported};
use sal_core::ast::ParamMode;
use sal_mir::mir::{MirFunction, MirLinkage, MirParam, MirType};
use std::fmt::Write as _;

/// `true` for a function that is never an exported symbol (its typed [`MirLinkage`]: every
/// compiler-synthesized helper; a user `function __sal_foo` is exported like any other).
pub(super) fn is_internal(f: &MirFunction) -> bool {
    f.linkage == MirLinkage::Internal
}

// @sace-calls is_reserved_c_symbol
/// `true` if exporting `symbol` would capture or clash with libc, the loader (`_start`), the
/// compiler runtime (`__stack_chk_fail`, `_`-prefixed names), `pthread_*`, the `sal_rt_*`
/// runtime (`sal_core::symbols::c`), or this emitter's own `sal_impl_*` definitions.
fn is_reserved_export(symbol: &str) -> bool {
    symbol.starts_with('_') || symbol.starts_with("sal_impl_") || sal_core::symbols::c::is_reserved_c_symbol(symbol)
}

// @sace-calls is_internal
// @sace-calls is_reserved_export
// @sace-calls c_name
/// Rejects an exported SAL function `f` whose C symbol is reserved.
pub(super) fn check_export(f: &MirFunction) -> Result<(), EmitError> {
    let name = f.name.as_str();
    let symbol = c_name(name);
    if is_internal(f) || !is_reserved_export(&symbol) {
        return Ok(());
    }
    Err(unsupported(TARGET, format!(
        "exporting function `{name}` as the reserved C symbol `{symbol}`, which would hijack or clash with libc, the loader, the compiler runtime or the SAL runtime; rename the function"
    )))
}

/// `true` if `f` is exported through a wrapper: it takes a `Slice` (entry-point view guards),
/// or (`native`) its native object signature differs from the C emitter's own.
pub(super) fn needs_wrapper(f: &MirFunction, native: bool) -> bool {
    let differs = |p: &MirParam| match (&p.ty, p.mode) {
        (MirType::Slice(_), _) => true,
        (MirType::Bool | MirType::Choice(_), ParamMode::Read | ParamMode::Take) | (MirType::Record(_), ParamMode::Take) => native,
        (MirType::String | MirType::Decimal | MirType::Unit | MirType::StrSlice, _) => native,
        _ => false,
    };
    let ret = matches!(f.ret, MirType::Bool | MirType::Unit | MirType::String | MirType::Decimal | MirType::Record(_) | MirType::Choice(_) | MirType::Slice(_) | MirType::StrSlice);
    !is_internal(f) && (f.params.iter().any(differs) || (native && ret))
}

/// The native-ABI-only failure of `f`: a `String` / `Decimal` / `Unit` value or a view result
/// has no conversion between the two conventions.
fn native_gap(f: &MirFunction) -> Result<(), EmitError> {
    let bad = |ty: &MirType| matches!(ty, MirType::String | MirType::Decimal | MirType::StrSlice);
    let param = f.params.iter().find(|p| bad(&p.ty) || p.ty == MirType::Unit).map(|p| &p.ty);
    let ret = (bad(&f.ret) || matches!(f.ret, MirType::Slice(_))).then_some(&f.ret);
    match param.or(ret) {
        Some(ty) => Err(unsupported(TARGET, format!(
            "exported function `{}` passing `{ty:?}` across the native object ABI (`--abi=native`, foreign externs or `edit` views select it): link `sal build` output instead",
            f.name
        ))),
        None => Ok(()),
    }
}

/// One wrapper parameter: `(declaration, argument of the implementation, setup statement)`.
// @sace-calls param_list
// @sace-calls c_local
// @sace-calls c_type
fn wrap_param(p: &MirParam, native: bool, uses: &mut CUses) -> Result<(String, String, String), EmitError> {
    let name = c_local(&p.name);
    let own = param_list(std::slice::from_ref(p), uses)?;
    if !native {
        return Ok((own, name, String::new()));
    }
    Ok(match (&p.ty, p.mode) {
        (MirType::Slice(elem), mode) => {
            let et = c_type(elem, uses)?;
            let nv = format!("sal_nview_{}", et.replace(' ', "_"));
            uses.slice_typedefs.insert(format!("typedef struct {{ {et} *ptr; int64_t len; int64_t list; }} {nv};"));
            let iv = c_type(&p.ty, uses)?;
            if mode == ParamMode::Edit {
                (format!("{nv} *restrict {name}"), format!("&sal_v_{name}"), format!("{iv} sal_v_{name} = {{ {name}->ptr, {name}->len }};"))
            } else {
                (format!("const {nv} *restrict {name}"), format!("({iv}){{ {name}->ptr, {name}->len }}"), String::new())
            }
        }
        (ty @ (MirType::Record(_) | MirType::Choice(_)), mode) => {
            let qual = if mode == ParamMode::Edit { "" } else { "const " };
            let by_ptr = mode == ParamMode::Edit || (mode == ParamMode::Read && matches!(ty, MirType::Record(_)));
            (format!("{qual}{} *restrict {name}", c_type(ty, uses)?), if by_ptr { name } else { format!("*{name}") }, String::new())
        }
        (MirType::Bool, ParamMode::Read | ParamMode::Take) => (format!("int64_t {name}"), format!("({name} != 0)"), String::new()),
        _ => (own, name, String::new()),
    })
}

/// Entry-point checks of every `Slice` parameter of `f` (each statement runs `fail`): a hostile
/// view (negative length, `NULL` base with elements, byte size past `PTRDIFF_MAX`), then any
/// `edit` view overlapping another view of the call.
// @sace-calls c_local
fn view_guards(f: &MirFunction, native: bool, fail: &str) -> String {
    let views: Vec<(String, String, bool, String)> = f.params.iter().filter(|p| matches!(p.ty, MirType::Slice(_))).map(|p| {
        let name = c_local(&p.name);
        let by_ptr = native || p.mode == ParamMode::Edit;
        let at = if by_ptr { format!("{name}->") } else { format!("{name}.") };
        let base = if native { format!("{at}ptr") } else { format!("{at}base") };
        (format!("{at}len"), base, p.mode == ParamMode::Edit, if by_ptr { format!("!{name} || ") } else { String::new() })
    }).collect();
    let mut out = String::new();
    for (len, base, _, null) in &views {
        let _ = writeln!(out, "    if ({null}{len} < 0 || (!{base} && {len} != 0) || (uint64_t){len} > (uint64_t)PTRDIFF_MAX / sizeof(*{base})) {{ {fail} }}");
    }
    for (i, (la, ba, ea, _)) in views.iter().enumerate() {
        for (lb, bb, _, _) in views.iter().skip(i + 1).filter(|(_, _, eb, _)| *ea || *eb) {
            let _ = writeln!(out, "    if ({la} > 0 && {lb} > 0 && (uintptr_t){ba} < (uintptr_t)({bb} + {lb}) && (uintptr_t){bb} < (uintptr_t)({ba} + {la})) {{ {fail} }}");
        }
    }
    out
}

// @sace-calls native_gap
// @sace-calls wrap_param
// @sace-calls view_guards
// @sace-calls c_type
// @sace-calls c_zero
// @sace-calls c_name
// @sace-calls trap
/// The exported definition of wrapped `f`: guards, argument conversion, then a call of its
/// `static` implementation `sal_impl_<name>`.
pub(super) fn emit_wrapper(f: &MirFunction, native: bool, uses: &mut CUses, out: &mut String) -> Result<(), EmitError> {
    if native {
        native_gap(f)?;
    }
    let (mut decls, mut args, mut setup) = (Vec::with_capacity(f.params.len() + 1), Vec::with_capacity(f.params.len()), String::new());
    for p in &f.params {
        let (decl, arg, pre) = wrap_param(p, native, uses)?;
        decls.push(decl);
        args.push(arg);
        if !pre.is_empty() {
            let _ = writeln!(setup, "    {pre}");
        }
    }
    let call = format!("{}({})", uses.fn_symbol(&f.name), args.join(", "));
    let dst = native && f.ret.is_aggregate();
    if dst {
        decls.push(format!("{} *restrict sal_dst", c_type(&f.ret, uses)?));
    }
    let (ret, tail, done) = match &f.ret {
        _ if dst => ("int64_t".to_string(), " 0".to_string(), format!("*sal_dst = {call};\n    return 0;")),
        MirType::Bool if native => ("int64_t".to_string(), " 0".to_string(), format!("return {call} ? 1 : 0;")),
        MirType::Unit if native => ("int64_t".to_string(), " 0".to_string(), format!("{call};\n    return 0;")),
        MirType::Unit => ("void".to_string(), String::new(), format!("{call};")),
        ty => (c_type(ty, uses)?, format!(" {}", c_zero(ty, uses)?), format!("return {call};")),
    };
    let guards = view_guards(f, native, &trap(uses, 5, &tail));
    let params = if decls.is_empty() { "void".to_string() } else { decls.join(", ") };
    let _ = writeln!(out, "{ret} {}({params}) {{\n{guards}{setup}    {done}\n}}\n", c_name(&f.name));
    Ok(())
}
