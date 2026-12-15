use sal_core::numeric::IntWidth;
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Default)]
pub struct CUses {
    pub arith_widths: BTreeSet<IntWidth>,
    pub int_casts: BTreeSet<(IntWidth, IntWidth)>,
    pub float_to_int: BTreeSet<(bool, IntWidth)>,
    pub uses_decimal: bool,
    pub uses_dec_from_f64: bool,
    pub uses_abort: bool,
    pub uses_memcpy: bool,
    /// Aggregate views have no standalone C implementation. Their headers
    /// describe the native object ABI, including compact in-memory tags.
    pub native_header: bool,
    /// Choices store their exact MIR tag width (a native header, or standalone C calling foreign
    /// externs, whose records must share the header's layout).
    pub native_tags: bool,
    pub fault_flag: bool,
    /// Phase 1.1.1 shift / rotate / index / assert helpers, emitted verbatim.
    pub p111_helpers: BTreeSet<String>,
    /// `Slice<T>` view typedefs, which the `--header` output needs as well.
    pub slice_typedefs: BTreeSet<String>,
    /// SAL functions defined `static` as `sal_impl_<name>` and exported through a wrapper.
    pub wrapped: BTreeSet<String>,
}

impl CUses {
    // @sace-calls c_name
    /// The C symbol a definition of, or call to, SAL function `name` uses.
    pub fn fn_symbol(&self, name: &str) -> String {
        let cname = super::c_ops::c_name(name);
        if self.wrapped.contains(name) { format!("sal_impl_{cname}") } else { cname }
    }

    // @sace-calls is_internal
    /// `"static "` for a wrapped implementation or a compiler-synthesized helper, else `""`.
    pub fn fn_storage(&self, f: &sal_mir::mir::MirFunction) -> &'static str {
        if self.wrapped.contains(&f.name) || super::c_export::is_internal(f) { "static " } else { "" }
    }
}

fn c_needs_stdlib(uses: &CUses) -> bool {
    !uses.fault_flag
        && (uses.uses_abort
            || !uses.arith_widths.is_empty()
            || !uses.int_casts.is_empty()
            || !uses.float_to_int.is_empty()
            || uses.uses_decimal)
}

pub fn c_width_suffix(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "i8",
        IntWidth::Int16 => "i16",
        IntWidth::Int32 => "i32",
        IntWidth::Int64 => "i64",
        IntWidth::Int128 => "i128",
        IntWidth::UInt8 => "u8",
        IntWidth::UInt16 => "u16",
        IntWidth::UInt32 => "u32",
        IntWidth::UInt64 => "u64",
        IntWidth::UInt128 => "u128",
    }
}

pub fn c_width_type(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "int8_t",
        IntWidth::Int16 => "int16_t",
        IntWidth::Int32 => "int32_t",
        IntWidth::Int64 => "int64_t",
        IntWidth::UInt8 => "uint8_t",
        IntWidth::UInt16 => "uint16_t",
        IntWidth::UInt32 => "uint32_t",
        IntWidth::Int128 => "__int128",
        IntWidth::UInt128 => "unsigned __int128",
        IntWidth::UInt64 => "uint64_t",
    }
}

fn c_width_bounds(w: IntWidth) -> (&'static str, &'static str) {
    match w {
        IntWidth::Int8 => ("INT8_MIN", "INT8_MAX"),
        IntWidth::Int16 => ("INT16_MIN", "INT16_MAX"),
        IntWidth::Int32 => ("INT32_MIN", "INT32_MAX"),
        IntWidth::Int64 => ("INT64_MIN", "INT64_MAX"),
        IntWidth::UInt8 => ("0", "UINT8_MAX"),
        IntWidth::UInt16 => ("0", "UINT16_MAX"),
        IntWidth::UInt32 => ("0", "UINT32_MAX"),
        IntWidth::Int128 => ("(-((__int128)(((unsigned __int128)1 << 127) - 1)) - 1)", "((__int128)(((unsigned __int128)1 << 127) - 1))"),
        IntWidth::UInt128 => ("0", "(~(unsigned __int128)0)"),
        IntWidth::UInt64 => ("0", "UINT64_MAX"),
    }
}

fn emit_c_arith_width(out: &mut String, w: IntWidth, fault_flag: bool) {
    let s = c_width_suffix(w);
    let t = c_width_type(w);
    let (lo, hi) = c_width_bounds(w);
    let (ov, dz) = if fault_flag {
        (
            "{ sal_fault = 1; sal_fault_code = 1; return 0; }",
            "{ sal_fault = 1; sal_fault_code = 2; return 0; }",
        )
    } else {
        ("abort();", "abort();")
    };
    let _ = writeln!(
        out,
        "#if defined(__GNUC__) || defined(__clang__)\n\
         static inline {t} sal_add_{s}({t} a, {t} b) {{ {t} r; if (__builtin_add_overflow(a, b, &r)) {ov} return r; }}\n\
         static inline {t} sal_sub_{s}({t} a, {t} b) {{ {t} r; if (__builtin_sub_overflow(a, b, &r)) {ov} return r; }}\n\
         static inline {t} sal_mul_{s}({t} a, {t} b) {{ {t} r; if (__builtin_mul_overflow(a, b, &r)) {ov} return r; }}\n\
         #else"
    );
    match w {
        IntWidth::Int128 | IntWidth::UInt128 => {
            let check = if w.is_signed() { format!("if (a == {lo} && b == -1) {ov}") } else { String::new() };
            let limit = if w.is_signed() { format!("a == {lo}") } else { "a != 0".to_string() };
            let _ = writeln!(out, "#error SAL 128-bit arithmetic requires overflow builtins\n#endif");
            for (op, symbol) in [("div", "/"), ("rem", "%")] {
                let _ = writeln!(out, "static inline {t} sal_{op}_{s}({t} a, {t} b) {{ if (b == 0) {dz} {check} return a {symbol} b; }}");
            }
            let _ = writeln!(out, "static inline {t} sal_neg_{s}({t} a) {{ if ({limit}) {ov} return -a; }}");
        }
        IntWidth::Int8 | IntWidth::Int16 | IntWidth::Int32 => {
            let _ = writeln!(
                out,
                "static inline {t} sal_add_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a + (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_sub_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a - (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_mul_{s}({t} a, {t} b) {{ int64_t r = (int64_t)a * (int64_t)b; if (r < {lo} || r > {hi}) {ov} return ({t})r; }}\n\
                 #endif\n\
                 static inline {t} sal_div_{s}({t} a, {t} b) {{ if (b == 0) {dz} if (a == {lo} && b == -1) {ov} return ({t})((int64_t)a / (int64_t)b); }}\n\
                 static inline {t} sal_rem_{s}({t} a, {t} b) {{ if (b == 0) {dz} if (a == {lo} && b == -1) {ov} return ({t})((int64_t)a % (int64_t)b); }}\n\
                 static inline {t} sal_neg_{s}({t} a) {{ if (a == {lo}) {ov} return ({t})(-(int64_t)a); }}"
            );
        }
        IntWidth::Int64 => {
            let _ = writeln!(
                out,
                "static inline int64_t sal_add_i64(int64_t a, int64_t b) {{ if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {ov} return a + b; }}\n\
                 static inline int64_t sal_sub_i64(int64_t a, int64_t b) {{ if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {ov} return a - b; }}\n\
                 static inline int64_t sal_mul_i64(int64_t a, int64_t b) {{ if (a > 0) {{ if (b > 0) {{ if (a > INT64_MAX / b) {ov} }} else if (b < 0) {{ if (b < INT64_MIN / a) {ov} }} }} else if (a < 0) {{ if (b > 0) {{ if (a < INT64_MIN / b) {ov} }} else if (b < 0) {{ if (a < INT64_MAX / b) {ov} }} }} return a * b; }}\n\
                 #endif\n\
                 static inline int64_t sal_div_i64(int64_t a, int64_t b) {{ if (b == 0) {dz} if (a == INT64_MIN && b == -1) {ov} return a / b; }}\n\
                 static inline int64_t sal_rem_i64(int64_t a, int64_t b) {{ if (b == 0) {dz} if (a == INT64_MIN && b == -1) {ov} return a % b; }}\n\
                 static inline int64_t sal_neg_i64(int64_t a) {{ if (a == INT64_MIN) {ov} return -a; }}"
            );
        }
        IntWidth::UInt8 | IntWidth::UInt16 | IntWidth::UInt32 => {
            let _ = writeln!(
                out,
                "static inline {t} sal_add_{s}({t} a, {t} b) {{ uint64_t r = (uint64_t)a + (uint64_t)b; if (r > {hi}) {ov} return ({t})r; }}\n\
                 static inline {t} sal_sub_{s}({t} a, {t} b) {{ if (a < b) {ov} return ({t})(a - b); }}\n\
                 static inline {t} sal_mul_{s}({t} a, {t} b) {{ uint64_t r = (uint64_t)a * (uint64_t)b; if (r > {hi}) {ov} return ({t})r; }}\n\
                 #endif\n\
                 static inline {t} sal_div_{s}({t} a, {t} b) {{ if (b == 0) {dz} return ({t})(a / b); }}\n\
                 static inline {t} sal_rem_{s}({t} a, {t} b) {{ if (b == 0) {dz} return ({t})(a % b); }}\n\
                 static inline {t} sal_neg_{s}({t} a) {{ if (a != 0) {ov} return 0; }}"
            );
        }
        IntWidth::UInt64 => {
            let _ = writeln!(
                out,
                "static inline uint64_t sal_add_u64(uint64_t a, uint64_t b) {{ if (a > UINT64_MAX - b) {ov} return a + b; }}\n\
                 static inline uint64_t sal_sub_u64(uint64_t a, uint64_t b) {{ if (a < b) {ov} return a - b; }}\n\
                 static inline uint64_t sal_mul_u64(uint64_t a, uint64_t b) {{ if (b != 0 && a > UINT64_MAX / b) {ov} return a * b; }}\n\
                 #endif\n\
                 static inline uint64_t sal_div_u64(uint64_t a, uint64_t b) {{ if (b == 0) {dz} return a / b; }}\n\
                 static inline uint64_t sal_rem_u64(uint64_t a, uint64_t b) {{ if (b == 0) {dz} return a % b; }}\n\
                 static inline uint64_t sal_neg_u64(uint64_t a) {{ if (a != 0) {ov} return 0; }}"
            );
        }
    }
}

fn emit_c_int_cast_helper(out: &mut String, src: IntWidth, dst: IntWidth, fault_flag: bool) {
    let ss = c_width_suffix(src);
    let ds = c_width_suffix(dst);
    let st = c_width_type(src);
    let dt = c_width_type(dst);
    let (dlo, dhi) = c_width_bounds(dst);
    let trap = if fault_flag {
        "{ sal_fault = 1; sal_fault_code = 3; return 0; }"
    } else {
        "abort();"
    };
    let check = match (src.is_signed(), dst.is_signed()) {
        (true, true) => format!("if (x < ({st}){dlo} || x > ({st}){dhi}) {trap}"),
        (false, _) => format!("if (x > ({st}){dhi}) {trap}"),
        (true, false) if dst.max_val() < src.max_val() => {
            format!("if (x < 0 || x > ({st}){dhi}) {trap}")
        }
        (true, false) => format!("if (x < 0) {trap}"),
    };
    let _ = writeln!(
        out,
        "static inline {dt} sal_cast_{ss}_{ds}({st} x) {{ {check} return ({dt})x; }}"
    );
}

fn emit_c_float_to_int_helper(out: &mut String, is_f32: bool, dst: IntWidth, fault_flag: bool) {
    let ftag = if is_f32 { "f32" } else { "f64" };
    let ft = if is_f32 { "float" } else { "double" };
    let ds = c_width_suffix(dst);
    let dt = c_width_type(dst);
    let trap = if fault_flag {
        "{ sal_fault = 1; sal_fault_code = 3; return 0; }"
    } else {
        "abort();"
    };
    let cond = match (is_f32, dst) {
        (false, IntWidth::Int8) => "x > -129.0 && x < 128.0",
        (false, IntWidth::Int16) => "x > -32769.0 && x < 32768.0",
        (false, IntWidth::Int32) => "x > -2147483649.0 && x < 2147483648.0",
        (_, IntWidth::Int128) => "x >= -0x1p127 && x < 0x1p127",
        (_, IntWidth::UInt128) => "x > -1.0 && x < 0x1p128",
        (false, IntWidth::Int64) => "x >= -0x1p63 && x < 0x1p63",
        (false, IntWidth::UInt8) => "x > -1.0 && x < 256.0",
        (false, IntWidth::UInt16) => "x > -1.0 && x < 65536.0",
        (false, IntWidth::UInt32) => "x > -1.0 && x < 4294967296.0",
        (false, IntWidth::UInt64) => "x > -1.0 && x < 0x1p64",
        (true, IntWidth::Int8) => "x > -129.0f && x < 128.0f",
        (true, IntWidth::Int16) => "x > -32769.0f && x < 32768.0f",
        (true, IntWidth::Int32) => "x >= -0x1p31f && x < 0x1p31f",
        (true, IntWidth::Int64) => "x >= -0x1p63f && x < 0x1p63f",
        (true, IntWidth::UInt8) => "x > -1.0f && x < 256.0f",
        (true, IntWidth::UInt16) => "x > -1.0f && x < 65536.0f",
        (true, IntWidth::UInt32) => "x > -1.0f && x < 0x1p32f",
        (true, IntWidth::UInt64) => "x > -1.0f && x < 0x1p64f",
    };
    let _ = writeln!(
        out,
        "static inline {dt} sal_{ftag}_to_{ds}({ft} x) {{ if (!({cond})) {trap} return ({dt})x; }}"
    );
}

/// The `SalU256` wide-integer kernel under the `Decimal128` runtime.
const C_DEC_U256: &str = include_str!("rt/c_dec_u256.c");

/// The checked `SalDecimal` constructors, arithmetic, comparisons and conversions.
const C_DEC_OPS: &str = include_str!("rt/c_dec_ops.c");

/// `sal_dec_from_f64`, emitted only when a float-to-decimal cast needs it (`<stdio.h>`).
const C_DEC_FROM_F64: &str = include_str!("rt/c_dec_from_f64.c");

pub fn emit_c_preamble(out: &mut String, uses: &CUses) {
    out.push_str(
        "/* Generated by SAL Stage 0 — zero-alloc C11 (ARM64 / x86-64 / RISC-V / ESP32) */\n\
         #include <stdint.h>\n#include <stdbool.h>\n\
         #if defined(__clang__) || defined(__GNUC__)\n\
         #pragma GCC diagnostic ignored \"-Wtautological-compare\"\n\
#pragma GCC diagnostic ignored \"-Wunused-function\"\n\
         #endif\n\
         #if defined(__clang__)\n\
         #pragma clang diagnostic ignored \"-Wself-assign\"\n\
         #endif\n\
         #if defined(__GNUC__) && !defined(__clang__)\n\
         #pragma GCC diagnostic ignored \"-Wmaybe-uninitialized\"\n\
         #endif\n",
    );
    if c_needs_stdlib(uses) {
        out.push_str("#include <stdlib.h>\n");
    }
    if uses.uses_memcpy {
        out.push_str("#include <string.h>\n");
    }
    if uses.uses_dec_from_f64 {
        out.push_str("#include <stdio.h>\n");
    }
    out.push('\n');
    if uses.fault_flag {
        // One flag pair per program: each emitted translation unit defines it weakly, so several
        // of them link together and a caller reads it through the header's `extern` declarations.
        out.push_str(
            "#if defined(__GNUC__) || defined(__clang__)\n__attribute__((weak)) int sal_fault = 0;\n__attribute__((weak)) int sal_fault_code = 0;\n\
             #else\nint sal_fault = 0;\nint sal_fault_code = 0;\n#endif\n\n",
        );
    }
    for &w in &uses.arith_widths {
        emit_c_arith_width(out, w, uses.fault_flag);
    }
    for &(src, dst) in &uses.int_casts {
        emit_c_int_cast_helper(out, src, dst, uses.fault_flag);
    }
    for &(is_f32, dst) in &uses.float_to_int {
        emit_c_float_to_int_helper(out, is_f32, dst, uses.fault_flag);
    }
    for typedef in &uses.slice_typedefs {
        out.push_str(typedef);
        out.push('\n');
    }
    for helper in &uses.p111_helpers {
        out.push_str(helper);
        out.push('\n');
    }
    if uses.uses_decimal {
        if uses.fault_flag {
            out.push_str(
                "#define SAL_DEC_TRAP(code) do { sal_fault = 1; sal_fault_code = (code); return (SalDecimal){ 0, 0 }; } while (0)\n\
                 #define SAL_INT_TRAP(code) do { sal_fault = 1; sal_fault_code = (code); return 0; } while (0)\n",
            );
        } else {
            out.push_str("#define SAL_DEC_TRAP(code) abort()\n#define SAL_INT_TRAP(code) abort()\n");
        }
        out.push_str(C_DEC_U256);
        out.push_str(C_DEC_OPS);
        if uses.uses_dec_from_f64 {
            out.push_str(C_DEC_FROM_F64);
        }
    }
    if c_needs_stdlib(uses) || uses.fault_flag {
        out.push('\n');
    }
}
