//! Native symbol policy shared by the Cranelift AOT and LLVM object backends.
//!
//! * Compiler-synthesized helpers (`__sal_max_Int`, `__sal_eq_<T>`, `__sal_closure_<N>`, the
//!   `f$proved` clones) have `MirLinkage::Internal` and are never global symbols: each
//!   separately compiled SAL object carries its own copy, so two objects must still link
//!   into one binary (`internal` in LLVM IR, `Linkage::Local` in Cranelift objects).
//! * A SAL function never defines a libc / libm / loader / compiler-runtime / `sal_rt_*`
//!   symbol as a global: `function memset` would capture every `llvm.memset` lowering,
//!   `function malloc` the runtime allocator, and `function abort` clashes with the trap
//!   stub's `declare void @abort()` (invalid IR). Exporting such a name is a clean error; an
//!   `internal` one (not an `--entry` root) is defined as `.sal.fn.<symbol>`, which neither a
//!   C identifier nor a SAL name can spell. The JIT keeps plain names: its libcalls resolve
//!   through the host process, never through JIT-defined functions. Only exported functions
//!   are checked, whatever their name: a user `function __sal_rt_x` is rejected like `memset`.

/// `true` if defining `symbol` as a global would capture or clash with a libc / libm /
/// loader / compiler-runtime / `sal_rt_*` symbol (SAL's own `__sal_*` helpers excepted): the
/// shared [`sal_core::symbols::c::is_reserved_c_symbol`] table every backend uses.
#[must_use]
pub(crate) fn is_reserved_c_symbol(symbol: &str) -> bool {
    sal_core::symbols::c::is_reserved_c_symbol(symbol)
}

// @sace-calls is_reserved_c_symbol
/// Object symbol of a SAL function that is not exported: a reserved `symbol` becomes
/// `.sal.fn.<symbol>`, any other one is kept.
#[must_use]
pub(crate) fn internal_fn_symbol(symbol: String) -> String {
    if is_reserved_c_symbol(&symbol) { format!(".sal.fn.{symbol}") } else { symbol }
}

// @sace-calls is_reserved_c_symbol
// @sace-calls mangle_symbol
/// Why the exported SAL function `name` cannot be exported from a native object, if it cannot.
#[must_use]
pub(crate) fn reserved_export_error(name: &str) -> Option<String> {
    let symbol = sal_mir::mir::mangle_symbol(name);
    is_reserved_c_symbol(&symbol).then(|| {
        format!(
            "`{name}` would be exported as the reserved C symbol `{symbol}`, which would hijack or clash with \
             libc, the compiler runtime or the `sal_rt_*` runtime; rename the function"
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_shared_reserved_symbol_is_reserved_natively() {
        for sym in sal_core::symbols::c::RESERVED_C_SYMBOLS {
            assert!(is_reserved_c_symbol(sym), "{sym}");
            assert!(reserved_export_error(sym).is_some(), "{sym}");
        }
    }

    #[test]
    fn reserved_names_rename_internally_and_refuse_export() {
        for sym in ["memset", "malloc", "abort", "main", "sal_rt_dec_add", "__multi3", "__sal_rt_stack_guard", "_Exit", "_start", "_exit", "_init", "_fini", "__stack_chk_fail", "pthread_mutex_lock", "pthread_self", "getrandom", "posix_memalign", "sigaction", "clock_gettime"] {
            assert!(is_reserved_c_symbol(sym), "{sym}");
            assert_eq!(internal_fn_symbol(sym.to_string()), format!(".sal.fn.{sym}"));
        }
        for sym in ["add", "entry", "kernel", "wait", "__sal_max_Int", "__sal_closure_0", "sal_ns_6memset"] {
            assert!(!is_reserved_c_symbol(sym), "{sym}");
            assert_eq!(internal_fn_symbol(sym.to_string()), sym);
        }
        assert!(reserved_export_error("memset").is_some_and(|m| m.contains("rename")));
        assert!(reserved_export_error("ffi::memset").is_none(), "namespaced names are mangled");
        assert!(reserved_export_error("__sal_max_Int").is_none() && reserved_export_error("kernel").is_none());
        assert!(reserved_export_error("__sal_rt_evil").is_some_and(|m| m.contains("`__sal_rt_evil`")), "user `__sal_rt_*` exports are reserved");
    }
}
