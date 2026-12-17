//! Reserved identifier tables shared by the checker and every backend: C11 / C23 keywords and
//! the C symbols a SAL export may never define ([`c`]), and the JavaScript names an emitted
//! identifier or loader key must never spell ([`js`]), and the trusted standard-library extern
//! boundary ([`STD_EXTERN_PREFIX`], [`STD_NAMESPACE`]).

/// Name prefix of a trusted SAL standard-library `extern function` (SAL 1.1.5): reserved
/// outside [`STD_NAMESPACE`]; inside it the extern declares its semantic effects instead of
/// `ffi`, may pass and return `String` / `Bytes` handles, and each handle it returns is fresh and
/// caller-owned (released at scope exit like an allocating builtin's result).
pub const STD_EXTERN_PREFIX: &str = "sal_std_";

/// Root namespace (`namespace stdlib.fs ... end`) whose externs may use [`STD_EXTERN_PREFIX`].
pub const STD_NAMESPACE: &str = "stdlib";

/// C keywords and reserved link-time symbols.
pub mod c {
    /// C11 keywords.
    pub const C11_KEYWORDS: &[&str] = &[
        "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float",
        "for", "goto", "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof",
        "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while", "_Alignas", "_Alignof",
        "_Atomic", "_Bool", "_Complex", "_Generic", "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    ];

    /// The C23 keywords C11 lacks (the C emitter escapes them too).
    pub const C23_KEYWORDS: &[&str] = &[
        "bool", "true", "false", "alignas", "alignof", "constexpr", "nullptr", "static_assert", "thread_local", "typeof",
        "typeof_unqual",
    ];

    /// Exact C symbols a SAL function may not export (sorted: [`is_reserved_c_symbol`] searches
    /// it): libc / libm, the C runtime entry and teardown (`_start`, `_init`, `_fini`, `_exit`),
    /// what `libsal_rt.a` (Rust `std`) resolves at link time (`getrandom`, `posix_memalign`,
    /// `sigaction`, `clock_gettime`, ...) and the `sal emit c` fault flag pair (`sal_fault`,
    /// `sal_fault_code`). `wait` / `time`-style POSIX names no backend calls stay usable.
    pub const RESERVED_C_SYMBOLS: &[&str] = &[
        "_exit", "_fini", "_init", "_start", "abort", "aligned_alloc", "atan2", "atan2f", "atexit", "bcmp", "bcopy", "bzero", "calloc", "ceil",
        "ceilf", "clock_gettime", "close", "cos", "cosf", "dl_iterate_phdr", "environ", "errno", "exit", "exp", "expf",
        "fabs", "fabsf", "fclose", "fflush", "floor", "floorf", "fma", "fmaf", "fmax", "fmaxf", "fmin", "fminf", "fmod", "fmodf", "fopen", "fprintf", "fputc", "fputs",
        "fread", "free", "fwrite", "getauxval", "getenv", "getrandom", "log", "logf", "longjmp", "main", "malloc", "memchr",
        "memcmp", "memcpy", "memmove", "memset", "mmap", "mprotect", "munmap", "nearbyint", "nearbyintf", "open",
        "posix_memalign", "pow", "powf", "printf", "putchar", "puts", "raise", "read", "realloc", "rint", "round", "roundf",
        "rust_begin_unwind", "rust_eh_personality", "sal_fault", "sal_fault_code", "setjmp", "sigaction", "sigaltstack",
        "signal", "sin", "sinf", "snprintf", "sprintf", "sqrt", "sqrtf", "strchr", "strcmp", "strcpy", "strlen", "strncmp",
        "strtod", "strtol", "syscall", "sysconf", "tan", "tanf", "trunc", "truncf", "write", "writev",
    ];

    /// The C standard (`"C11"` or `"C23"`) that makes `name` a keyword, if one does.
    #[must_use]
    pub fn keyword_standard(name: &str) -> Option<&'static str> {
        if C11_KEYWORDS.contains(&name) {
            Some("C11")
        } else {
            C23_KEYWORDS.contains(&name).then_some("C23")
        }
    }

    // @sace-calls keyword_standard
    /// `true` if `name` is a C11 or C23 keyword.
    #[must_use]
    pub fn is_c_keyword(name: &str) -> bool {
        keyword_standard(name).is_some()
    }

    /// `true` if defining `symbol` as a global would capture or clash with a libc / libm /
    /// loader / compiler-runtime symbol (every `__*` and `_X*` name C11 §7.1.3 reserves, SAL's
    /// own `__sal_*` helpers excepted), `pthread_*`, or the `sal_rt_*` runtime.
    #[must_use]
    pub fn is_reserved_c_symbol(symbol: &str) -> bool {
        let own_helper = symbol.starts_with("__sal_") && !symbol.starts_with("__sal_rt_");
        let upper = symbol.strip_prefix('_').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_uppercase()));
        symbol.starts_with("sal_rt_")
            || symbol.starts_with("pthread_")
            || upper
            || (symbol.starts_with("__") && !own_helper)
            || RESERVED_C_SYMBOLS.binary_search(&symbol).is_ok()
    }
}

/// JavaScript reserved words and property keys.
pub mod js {
    /// Strict-mode reserved words plus the globals emitted JS relies on: a SAL name that would
    /// shadow one of them is prefixed with `sal_`.
    pub const JS_RESERVED: &[&str] = &[
        "arguments", "await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
        "else", "enum", "eval", "export", "extends", "false", "finally", "for", "function", "if", "implements", "import", "in",
        "instanceof", "interface", "let", "new", "null", "package", "private", "protected", "public", "return", "static",
        "super", "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield", "undefined",
        "NaN", "Infinity", "globalThis", "Object", "Array", "Number", "BigInt", "Math", "String", "Error", "RangeError",
        "TextEncoder", "Symbol", "SAL_TRAPS", "SAL_SLICE", "SAL_DEC_MAX_COEFF", "SAL_DEC_MAX_SCALE",
    ];

    /// Property keys with built-in meaning: an export named `then` makes a module namespace or
    /// loader result thenable (`await` calls it), a `__proto__` key (or a `[[Set]]` of one, as
    /// `Object.assign` and `out[k] = v` do) replaces the prototype, and `constructor` /
    /// `toString` / `valueOf` shadow the methods every coercion and `instanceof` relies on.
    pub const JS_DANGEROUS_PROPS: &[&str] = &["then", "__proto__", "constructor", "toString", "valueOf"];

    /// `true` if `name` is a [`JS_RESERVED`] word or a [`JS_DANGEROUS_PROPS`] key: an emitted
    /// identifier, record field or export must not spell it verbatim.
    #[must_use]
    pub fn is_js_reserved(name: &str) -> bool {
        JS_RESERVED.contains(&name) || JS_DANGEROUS_PROPS.contains(&name)
    }
}

#[cfg(test)]
mod tests {
    use super::{c, js};

    #[test]
    fn c_tables_are_sorted_disjoint_and_cover_every_backend_rule() {
        assert!(c::RESERVED_C_SYMBOLS.windows(2).all(|w| w[0] < w[1]), "RESERVED_C_SYMBOLS must stay sorted");
        assert!(c::C11_KEYWORDS.iter().all(|k| !c::C23_KEYWORDS.contains(k)));
        assert_eq!(c::keyword_standard("while"), Some("C11"));
        assert_eq!(c::keyword_standard("nullptr"), Some("C23"));
        assert!(!c::is_c_keyword("kernel"));
        for sym in ["memset", "malloc", "main", "sal_rt_dec_add", "__multi3", "__sal_rt_stack_guard", "_Exit", "_start", "__stack_chk_fail", "pthread_self", "getrandom", "sal_fault"] {
            assert!(c::is_reserved_c_symbol(sym), "{sym}");
        }
        for sym in ["add", "wait", "__sal_max_Int", "sal_ns_6memset"] {
            assert!(!c::is_reserved_c_symbol(sym), "{sym}");
        }
    }

    #[test]
    fn js_dangerous_props_are_reserved() {
        for name in ["then", "__proto__", "constructor", "toString", "valueOf", "class", "BigInt"] {
            assert!(js::is_js_reserved(name), "{name}");
        }
        assert!(!js::is_js_reserved("total") && !js::is_js_reserved("thenable"));
    }
}
