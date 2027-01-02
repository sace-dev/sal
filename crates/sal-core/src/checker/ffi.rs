//! SAL 1.1.4 Track D3: C-ABI rules of a foreign `extern function`, i.e. one whose name does
//! not start with `sal_rt_` (the runtime keeps its own word ABI).
//!
//! * **FFI-0**: `sal_rt_*` names are reserved for the SAL runtime. User code may declare only
//!   [`RT_DECLARABLE`] and the fiber calls of [`fiber_externs`] (exact signatures, nothing a
//!   `Secret<T>` could flow into); anything else
//!   would skip FFI-1, the C-ABI table and the `ffi` taint sink. A foreign name must not be a
//!   C keyword either: the `--header` would escape it and no longer match the object symbol.
//! * **FFI-1**: it must declare `effects [ffi]`. Callers then need `ffi` in their own budget
//!   through ordinary effect subsumption (**FFI-2**), and the `Secret<T>` taint rules keep
//!   rejecting `ffi` sinks.
//! * Every parameter and the result must have a C-ABI-safe type (the table of
//!   `docs/design/SAL_1_1_4_SECRET_AND_TOOLING.md` §4, lowered by `sal_mir::mir::ffi_abi`):
//!   `Int8`..`Int64`, `UInt8`..`UInt64`, `Float32` / `Float64`, `Bool`, plain records, fixed
//!   arrays and payload-free choices of those, `read` `Slice<T>` / `StrSlice` parameters, and
//!   `Unit`, `Option<T>` or `Result<T, E>` (integer `E`) results. The C status of a `Result` is an
//!   `int32_t`, so `E` must hold every status (P2-17g): `Int32`, `Int64` or `Int`, never a narrower
//!   or unsigned type that would silently truncate or wrap a status code. Anything else (`Int128`,
//!   `String`, `Bytes`, `Decimal`, `Own`, containers, choices with payload, `Secret<T>`,
//!   function types) is ``type `T` is not C-ABI safe in extern``.
//! * **FFI-STD** (SAL 1.1.5): a `sal_std_*` name ([`STD_EXTERN_PREFIX`]) is reserved for the
//!   standard library. Only inside `namespace stdlib.*` it declares the semantic effects it
//!   performs instead of `ffi` (so `Secret<T>` stays barred from `stdlib.log` / `stdlib.fs` by
//!   their `log` / `io` sink effects, while sink-free `stdlib.crypto` may take secrets), and on top
//!   of the C-ABI table it passes `String` / `Bytes` handles (never `edit`), `Secret<Bytes>` and
//!   `Secret<T>` of a plain value when no effect is a secret sink, and returns `String`, `Bytes`
//!   or `Secret<Bytes>`, bare or as the payload of an `Option` / `Result`. What a declaration
//!   claims is never trusted on its own: [`std_policy`] pins each `sal_std_<subsystem>_*` name
//!   to its home namespace and mandatory effects, and keeps `Secret<T>` to `stdlib.crypto`.

use super::{Diagnostic, SymbolTable, diag};
use crate::ast::{FnSig, ParamMode, Span, TypeExpr};
use crate::builtins::effects::SECRET_SINK_EFFECTS;
use crate::builtins::types::{self, FLOAT};
use crate::numeric::IntWidth;
use crate::symbols::{STD_EXTERN_PREFIX, STD_NAMESPACE};

mod fiber_externs;
mod std_policy;

/// Nesting bound for record / array / unit resolution (declarations are acyclic by value).
const MAX_FFI_DEPTH: usize = 32;

/// Fixed-width integers up to 64 bits (`Int`, `Int8`..`Int64`, `UInt8`..`UInt64`).
fn is_ffi_code(name: &str) -> bool {
    IntWidth::from_type_name(name).is_some_and(|w| w.bit_width() <= 64)
}

/// C-ABI scalars: up to 64-bit integers, binary floats, and `Bool`.
// @sace-calls is_ffi_code
fn is_ffi_scalar(name: &str) -> bool {
    name == "Bool" || types::has_flag(name, FLOAT) || is_ffi_code(name)
}

/// `Result` error types that cannot hold every `int32_t` status (truncated or sign-wrapped).
fn is_narrow_status(name: &str) -> bool {
    IntWidth::from_type_name(name).is_some_and(|w| w.bit_width() <= 64 && (!w.is_signed() || w.bit_width() < 32))
}

/// Runtime externs a module may still declare, as `(name, read parameter types, result, needs
/// alloc)`: the allocation probe, the `Pool` / `Bytes` releases (no builtin frees those; they
/// must declare `effects [alloc]`), and the pure structural-hash helpers `mono` declares itself.
/// No parameter type admits a `Secret<T>` argument.
const RT_DECLARABLE: [(&str, &[&str], &str, bool); 6] = [
    ("sal_rt_live_allocations", &[], "Int", false),
    ("sal_rt_pool_drop", &["Int"], "Int", true),
    ("sal_rt_bytes_drop", &["Bytes"], "Int", true),
    ("sal_rt_hash_init", &[], "UInt64", false),
    ("sal_rt_hash_mix", &["UInt64", "Int"], "UInt64", false),
    ("sal_rt_dec_hash", &["UInt64", "Decimal"], "UInt64", false),
];

/// `true` if `sig` is exactly one of the [`RT_DECLARABLE`] runtime externs.
fn rt_declarable(sig: &FnSig, symbol: &str) -> bool {
    let named = |ty: &TypeExpr, want: &str| matches!(ty, TypeExpr::Named(n) if n == want);
    RT_DECLARABLE.iter().any(|&(name, params, ret, alloc)| {
        let params_ok = params.len() == sig.params.len()
            && params.iter().zip(&sig.params).all(|(want, p)| p.mode == ParamMode::Read && named(&p.ty, want));
        name == symbol && params_ok && named(&sig.ret, ret) && (!alloc || sig.effects.effects.contains("alloc"))
    })
}

// @sace-calls rt_declarable
// @sace-calls ffi_param_violation
// @sace-calls ffi_ret_violation
// @sace-calls ffi_abi_diag
// @sace-calls check_std_extern
// @sace-calls push_narrow_status
/// Apply FFI-0, FFI-STD, FFI-1 and the C-ABI type table to the (resolved) extern `sig`.
pub(super) fn check_extern_ffi(sig: &FnSig, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let symbol = sig.name.rsplit("::").next().unwrap_or(&sig.name);
    if symbol.starts_with("sal_rt_") {
        // @sace-calls is_fiber_extern
        if !rt_declarable(sig, symbol) && !fiber_externs::is_fiber_extern(sig, symbol) {
            diags.push(diag(
                &sig.name,
                sig.span,
                format!("extern function names starting with `sal_rt_` are reserved for the SAL runtime: `{}`", sig.name),
                Some(
                    "rename the foreign function (with `effects [ffi]`); only `sal_rt_live_allocations() returns Int`, \
                     `sal_rt_pool_drop(handle: Int) returns Int effects [alloc]`, \
                     `sal_rt_bytes_drop(handle: Bytes) returns Int effects [alloc]` and the exact \
                     `sal_rt_hash_init` / `sal_rt_hash_mix` / `sal_rt_dec_hash` helpers may be declared"
                        .to_string(),
                ),
            ));
        }
        return;
    }
    if symbol.starts_with(STD_EXTERN_PREFIX) {
        check_std_extern(sig, symbol, table, diags);
        return;
    }
    if let Some(standard) = crate::symbols::c::keyword_standard(symbol) {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function name `{symbol}` is a {standard} keyword"),
            Some("rename it: a C header must escape the keyword, so its prototype could not name the linked symbol".to_string()),
        ));
    }
    if !sig.effects.effects.contains("ffi") {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function `{}` must declare effects [ffi]", sig.name),
            Some("add `effects [ffi]` to the extern (its callers need `ffi` in their effects too)".to_string()),
        ));
    }
    // Unknown types already have their own diagnostic.
    for p in sig.params.iter().filter(|p| table.is_valid_type(&p.ty)) {
        if let Some(bad) = ffi_param_violation(&p.ty, p.mode, table) {
            diags.push(ffi_abi_diag(sig, p.span, bad));
        }
    }
    if let Some(bad) = ffi_ret_violation(&sig.ret, table).filter(|_| table.is_valid_type(&sig.ret)) {
        diags.push(ffi_abi_diag(sig, sig.span, bad));
    }
    push_narrow_status(sig, table, diags);
}

// @sace-calls narrow_status
/// Reject a `Result` error type too narrow for the C `int32_t` status (P2-17g).
fn push_narrow_status(sig: &FnSig, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    if let Some(code) = narrow_status(&sig.ret, table) {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!(
                "`Result` error type `{code}` of extern function `{}` cannot hold its C `int32_t` status: status codes would be silently truncated or wrapped",
                sig.name
            ),
            Some("declare the error type as `Int32` (or `Int64` / `Int`)".to_string()),
        ));
    }
}

// @sace-calls peel_units
/// The error type `E` of a `Result<T, E>` result when it is narrower than the `int32_t` status.
// @sace-calls is_narrow_status
fn narrow_status<'a>(ty: &'a TypeExpr, table: &'a SymbolTable) -> Option<&'a TypeExpr> {
    match table.peel_units(ty) {
        TypeExpr::Generic { name, args } if name == "Result" && args.len() == 2 => {
            matches!(table.peel_units(&args[1]), TypeExpr::Named(n) if is_narrow_status(n)).then_some(&args[1])
        }
        _ => None,
    }
}

fn ffi_abi_diag(sig: &FnSig, span: Span, bad: &TypeExpr) -> Diagnostic {
    diag(
        &sig.name,
        span,
        format!("type `{bad}` is not C-ABI safe in extern function `{}`", sig.name),
        Some(
            "use Int8..Int64, UInt8..UInt64, Float32/Float64, Bool, plain records or arrays, read Slice<T>/StrSlice \
             parameters, or Unit/Option<T>/Result<T, Int> results"
                .to_string(),
        ),
    )
}

/// `ty` with `unit` aliases replaced by their base type (kept for `std_policy`).
// @sace-calls peel_units
fn ffi_base<'a>(ty: &'a TypeExpr, table: &'a SymbolTable) -> &'a TypeExpr {
    table.peel_units(ty)
}

// @sace-calls peel_units
/// The first type inside `ty` that is not a plain C value (a scalar, or a non-generic record,
/// fixed array or payload-free choice made only of plain values).
// @sace-calls is_ffi_scalar
fn ffi_plain_violation<'a>(ty: &'a TypeExpr, table: &'a SymbolTable, depth: usize) -> Option<&'a TypeExpr> {
    if depth > MAX_FFI_DEPTH {
        return Some(ty);
    }
    match table.peel_units(ty) {
        TypeExpr::Named(n) if is_ffi_scalar(n) => None,
        TypeExpr::Named(n) => {
            if let Some(r) = table.records.get(n).filter(|r| r.type_params.is_empty()) {
                r.fields.iter().find_map(|f| ffi_plain_violation(&f.ty, table, depth + 1))
            } else if table.choices.get(n).is_some_and(|c| c.type_params.is_empty() && c.variants.iter().all(|v| v.fields.is_empty())) {
                None
            } else {
                Some(ty)
            }
        }
        TypeExpr::Array { elem, .. } => ffi_plain_violation(elem, table, depth + 1),
        TypeExpr::Generic { .. }
        | TypeExpr::Fn { .. }
        | TypeExpr::IntLit(_)
        | TypeExpr::Binary { .. }
        | TypeExpr::Group(_) => Some(ty),
    }
}

// @sace-calls peel_units
// @sace-calls ffi_plain_violation
/// A parameter is a plain value, or a `read` `Slice<T>` (plain `T`) / `StrSlice` view.
fn ffi_param_violation<'a>(ty: &'a TypeExpr, mode: ParamMode, table: &'a SymbolTable) -> Option<&'a TypeExpr> {
    match table.peel_units(ty) {
        TypeExpr::Named(n) if n == "StrSlice" => (mode == ParamMode::Edit).then_some(ty),
        TypeExpr::Generic { name, args } if name == "Slice" && args.len() == 1 => {
            if mode == ParamMode::Edit { Some(ty) } else { ffi_plain_violation(&args[0], table, 1) }
        }
        _ => ffi_plain_violation(ty, table, 0),
    }
}

// @sace-calls ffi_plain_violation
// @sace-calls ret_violation
/// A result is `Unit`, a plain value, `Option<T>` or `Result<T, E>` (plain `T`, integer `E`).
fn ffi_ret_violation<'a>(ty: &'a TypeExpr, table: &'a SymbolTable) -> Option<&'a TypeExpr> {
    ret_violation(ty, table, &|t| ffi_plain_violation(t, table, 1))
}

// @sace-calls peel_units
/// A result is `Unit`, a value `payload` accepts, or `Option<T>` / `Result<T, E>` of one
/// (integer `E`).
// @sace-calls is_ffi_code
fn ret_violation<'a>(ty: &'a TypeExpr, table: &'a SymbolTable, payload: &dyn Fn(&'a TypeExpr) -> Option<&'a TypeExpr>) -> Option<&'a TypeExpr> {
    match table.peel_units(ty) {
        TypeExpr::Named(n) if n == "Unit" => None,
        TypeExpr::Generic { name, args } if name == "Option" && args.len() == 1 => payload(&args[0]),
        TypeExpr::Generic { name, args } if name == "Result" && args.len() == 2 => payload(&args[0]).or_else(|| match table.peel_units(&args[1]) {
            TypeExpr::Named(n) if is_ffi_code(n) => None,
            _ => Some(&args[1]),
        }),
        _ => payload(ty),
    }
}

// @sace-calls in_stdlib
// @sace-calls std_param_violation
// @sace-calls std_ret_violation
// @sace-calls ffi_abi_diag
// @sace-calls push_narrow_status
// @sace-calls check_std_policy
/// FFI-STD: the trusted `sal_std_*` boundary (see the module docs).
fn check_std_extern(sig: &FnSig, symbol: &str, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    if !in_stdlib(sig) {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function names starting with `sal_std_` are reserved for the SAL standard library: `{}`", sig.name),
            Some("rename the foreign function (with `effects [ffi]`); `sal_std_*` externs belong to `namespace stdlib.*`".to_string()),
        ));
        return;
    }
    let Some(secrets) = std_policy::check_std_policy(sig, symbol, table, diags) else { return };
    // Non-crypto secrets were already rejected by the policy.
    let sink = secrets && sig.effects.contains_any(&SECRET_SINK_EFFECTS);
    for p in sig.params.iter().filter(|p| table.is_valid_type(&p.ty)) {
        match std_param_violation(&p.ty, p.mode, table) {
            Some(StdParam::Unsafe(bad)) => diags.push(ffi_abi_diag(sig, p.span, bad)),
            Some(StdParam::Secret) if sink => diags.push(diag(
                &sig.name,
                p.span,
                format!("information-flow violation: extern function `{}` with effects {} cannot take `{}`", sig.name, sig.effects, p.ty),
                Some("only a standard-library extern without `io` / `log` / `net` / `hw` / `ffi` effects may take a `Secret<T>`".to_string()),
            )),
            Some(StdParam::Secret) | None => {}
        }
    }
    if let Some(bad) = std_ret_violation(&sig.ret, table).filter(|_| table.is_valid_type(&sig.ret)) {
        diags.push(ffi_abi_diag(sig, sig.span, bad));
    }
    push_narrow_status(sig, table, diags);
}

/// `true` for a signature declared inside `namespace stdlib` or one nested in it.
fn in_stdlib(sig: &FnSig) -> bool {
    sig.namespace.first().map(String::as_str) == Some(STD_NAMESPACE)
}

/// What a `sal_std_*` parameter type needs beyond the plain C-ABI table.
enum StdParam<'a> {
    /// Not passable at all.
    Unsafe(&'a TypeExpr),
    /// A `Secret<T>`: passable only into an extern without secret-sink effects.
    Secret,
}

// @sace-calls peel_units
/// The `Secret<T>` payload `T` of `ty`, if it is one.
fn secret_payload<'a>(ty: &'a TypeExpr, table: &'a SymbolTable) -> Option<&'a TypeExpr> {
    match table.peel_units(ty) {
        TypeExpr::Generic { name, args } if name == "Secret" && args.len() == 1 => args.first(),
        _ => None,
    }
}

// @sace-calls peel_units
/// `ty` is the runtime handle type `want` (`String` / `Bytes`), one `int64_t` word in C.
fn is_handle(ty: &TypeExpr, table: &SymbolTable, want: &[&str]) -> bool {
    matches!(table.peel_units(ty), TypeExpr::Named(n) if want.contains(&n.as_str()))
}

// @sace-calls secret_payload
// @sace-calls is_handle
// @sace-calls ffi_plain_violation
// @sace-calls ffi_param_violation
/// A `sal_std_*` parameter: a `read` / `take` `String` / `Bytes` handle, a `Secret<Bytes>` or
/// `Secret<T>` of a plain value, or anything the C-ABI table accepts.
fn std_param_violation<'a>(ty: &'a TypeExpr, mode: ParamMode, table: &'a SymbolTable) -> Option<StdParam<'a>> {
    let unsafe_if = |bad: bool| bad.then_some(StdParam::Unsafe(ty));
    match secret_payload(ty, table) {
        Some(inner) if is_handle(inner, table, &["Bytes"]) => unsafe_if(mode == ParamMode::Edit).or(Some(StdParam::Secret)),
        Some(inner) => unsafe_if(ffi_plain_violation(inner, table, 1).is_some()).or(Some(StdParam::Secret)),
        None if is_handle(ty, table, &["String", "Bytes"]) => unsafe_if(mode == ParamMode::Edit),
        None => ffi_param_violation(ty, mode, table).map(StdParam::Unsafe),
    }
}

// @sace-calls ret_violation
// @sace-calls secret_payload
// @sace-calls is_handle
// @sace-calls ffi_plain_violation
/// A `sal_std_*` result: anything the C-ABI table accepts, or `String` / `Bytes` /
/// `Secret<Bytes>`, bare or as an `Option` / `Result` payload.
fn std_ret_violation<'a>(ty: &'a TypeExpr, table: &'a SymbolTable) -> Option<&'a TypeExpr> {
    let handle = |t: &'a TypeExpr| is_handle(t, table, &["String", "Bytes"]) || secret_payload(t, table).is_some_and(|i| is_handle(i, table, &["Bytes"]));
    ret_violation(ty, table, &|t| if handle(t) { None } else { ffi_plain_violation(t, table, 1) })
}

#[cfg(test)]
mod tests {
    use crate::{check_module, parse_module};

    fn errors(src: &str) -> Vec<String> {
        let module = parse_module(src).map_err(|e| e.to_string());
        match module.map(|m| check_module(&m)) {
            Ok(Ok(())) => Vec::new(),
            Ok(Err(e)) => e.diagnostics.into_iter().map(|d| d.message).collect(),
            Err(e) => vec![e],
        }
    }

    const ROWS: &str = "record P\n  x: Int32\n  y: Float64\n  grid: Array<UInt8, 4>\nend\nunit Cents: Int64\n\
        extern function f1(a: Int8, b: UInt64, c: Float32, d: Bool, e: Cents) returns Int16 effects [ffi]\n\
        extern function f2(p: P, edit q: P, edit n: Int) returns P effects [ffi]\n\
        extern function f3(s: Slice<Int32>, t: StrSlice) returns Option<P> effects [ffi]\n\
        extern function f4(x: Int) returns Result<Float64, Int32> effects [ffi, io]\n\
        extern function f5() returns Unit effects [ffi]\n\
        extern function sal_rt_live_allocations() returns Int\n\
        extern function sal_rt_pool_drop(handle: Int) returns Int effects [alloc]\n\
        extern function sal_rt_bytes_drop(handle: Bytes) returns Int effects [alloc]\n\
        extern function sal_rt_hash_mix(acc: UInt64, word: Int) returns UInt64\n\
        extern function sal_rt_chan_recv(channel: Int, edit out: Int) returns Int effects [concurrent]\n";

    #[test]
    fn every_c_abi_row_is_accepted() {
        assert_eq!(errors(ROWS), Vec::<String>::new());
    }

    #[test]
    fn missing_ffi_effect_is_rejected() {
        let errs = errors("extern function hostTick(x: Int) returns Int effects [io]\n");
        assert_eq!(errs, vec!["extern function `hostTick` must declare effects [ffi]".to_string()]);
    }

    #[test]
    fn unsafe_types_are_rejected() {
        for (ty, bad) in [
            ("x: Int128", "Int128"),
            ("x: UInt128", "UInt128"),
            ("x: String", "String"),
            ("x: Bytes", "Bytes"),
            ("x: Decimal", "Decimal"),
            ("x: List<Int>", "List<Int>"),
            ("x: Own<Int>", "Own<Int>"),
            ("x: Secret<Int>", "Secret<Int>"),
            ("edit s: Slice<Int>", "Slice<Int>"),
            ("x: Option<Int>", "Option<Int>"),
            ("x: Shape", "Shape"),
        ] {
            let src = format!("choice Shape\n  Dot\n  Box(w: Int)\nend\nextern function g({ty}) returns Unit effects [ffi]\n");
            let want = format!("type `{bad}` is not C-ABI safe in extern function `g`");
            assert_eq!(errors(&src), vec![want], "{ty}");
        }
        let errs = errors("extern function g() returns Result<Int, String> effects [ffi]\n");
        assert_eq!(errs, vec!["type `String` is not C-ABI safe in extern function `g`".to_string()]);
        let callback = errors("extern function g(cb: Fn(Int) returns Int) returns Unit effects [ffi]\n");
        assert!(callback.iter().any(|e| e.contains("is not C-ABI safe in extern")), "{callback:?}");
    }

    #[test]
    fn reserved_runtime_names_and_c_keywords_are_rejected() {
        let reserved = "extern function names starting with `sal_rt_` are reserved for the SAL runtime";
        for src in [
            "extern function sal_rt_evil(x: Secret<Int>) returns Int\n",
            "extern function sal_rt_io_print_i64(x: Secret<Int>) returns Int\n",
            "extern function sal_rt_magic(s: String) returns Int128\n",
            "extern function sal_rt_evil(x: Int) returns Int effects [ffi]\n",
            "extern function sal_rt_pool_drop(handle: Int) returns Int\n",
            "extern function sal_rt_pool_drop(edit handle: Int) returns Int effects [alloc]\n",
            "extern function sal_rt_bytes_drop(handle: Secret<Bytes>) returns Int effects [alloc]\n",
            "extern function sal_rt_live_allocations(x: Int) returns Int\n",
            "namespace rt\n  extern function sal_rt_hash_mix(acc: UInt64, word: Secret<Int>) returns UInt64\nend\n",
            "extern function sal_rt_hash_init() returns Int\n",
        ] {
            let errs = errors(src);
            assert!(errs.iter().any(|e| e.starts_with(reserved)), "{src}: {errs:?}");
        }
        let errs = errors("extern function register(x: Int) returns Int effects [ffi]\n");
        assert_eq!(errs, vec!["extern function name `register` is a C11 keyword".to_string()]);
        let errs = errors("namespace c\n  extern function typeof(x: Int) returns Int effects [ffi]\nend\n");
        assert_eq!(errs, vec!["extern function name `typeof` is a C23 keyword".to_string()]);
    }
}
