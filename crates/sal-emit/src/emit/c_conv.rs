//! C11 renderings of the `SAL-MIR` operators that need runtime helpers, over already rendered
//! operands: checked shifts / rotates / array indices (count `0 <= n < bits`, no UB on
//! promotion or signed shifts), exact `Decimal128` arithmetic and ordering, checked numeric
//! casts, the libc-backed `String` builtins (`strcmp` / `strlen` / bounds-checked
//! `sal_str_byte_at`), and scalar `Slice<T>` views. Each returns `(code, may_trap)`: a trapping
//! rendering is sequenced like a call by the expression printer; [`may_fault`] names the
//! expressions whose rendering may raise `sal_fault` under `--fault=flag`.

#![forbid(unsafe_code)]

use super::c_ops::{TARGET, c_type, trap};
use super::c_runtime::{CUses, c_width_suffix, c_width_type};
use super::super::p112_views::render_view;
use super::super::common::unsigned_width;
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirExpr, MirExprKind, MirType, ViewOp};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

/// `true` for an expression whose rendering may raise `sal_fault`: checked integer / `Decimal`
/// arithmetic, shifts and rotates, checked casts, bounds-checked indices and views, runtime
/// builtins, and every call (a SAL callee or a foreign-extern shim may fault).
pub fn may_fault(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Unary { op: UnaryOp::Neg, operand } => matches!(operand.ty, MirType::Int(_) | MirType::Decimal),
        MirExprKind::Binary { op, lhs, .. } => match &lhs.ty {
            MirType::Int(_) => matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr),
            MirType::Decimal => matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul),
            _ => false,
        },
        MirExprKind::Cast(inner) => match (&inner.ty, &e.ty) {
            (src, dst) if src == dst => false,
            (MirType::Int(s), MirType::Int(d)) => !IntWidth::can_widen(*s, *d),
            (MirType::Decimal, _) | (_, MirType::Decimal) | (MirType::Float32 | MirType::Float64, MirType::Int(_)) => true,
            _ => false,
        },
        MirExprKind::View { op, .. } => matches!(op, ViewOp::SubSlice | ViewOp::SliceGet),
        MirExprKind::Call { .. } | MirExprKind::Runtime { .. } | MirExprKind::Rotate { .. } | MirExprKind::ArrayGet { .. } => true,
        _ => false,
    }
}

/// Registers the checked `shl` / `shr` / `rotl` / `rotr` helper for a value and count width.
// @sace-calls shift_fn
pub fn shift_helper(uses: &mut CUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    shift_fn(uses, op, w, cw, true)
}

/// Registers the unguarded `_proved` helper of a shift / rotate whose count is certified.
// @sace-calls shift_fn
pub fn shift_helper_proved(uses: &mut CUses, op: &str, w: IntWidth, cw: IntWidth) -> String {
    shift_fn(uses, op, w, cw, false)
}

/// The `shl` / `shr` / `rotl` / `rotr` helper, guarded by the count check when `checked`.
// @sace-calls c_width_suffix
// @sace-calls c_width_type
// @sace-calls unsigned_width
// @sace-calls trap
fn shift_fn(uses: &mut CUses, op: &str, w: IntWidth, cw: IntWidth, checked: bool) -> String {
    let name = format!("sal_{op}_{}_{}{}", c_width_suffix(w), c_width_suffix(cw), if checked { "" } else { "_proved" });
    let (t, ct, ut) = (c_width_type(w), c_width_type(cw), c_width_type(unsigned_width(w)));
    let bits = w.bit_width();
    let carrier = if bits == 128 { ut } else { "uint64_t" };
    let neg = if cw.is_signed() { "n < 0 || " } else { "" };
    let body = match op {
        "shl" => format!("return ({t})({ut})(({carrier})({ut})a << n);"),
        "shr" if w.is_signed() => format!("return ({t})(a < 0 ? ~(~a >> n) : a >> n);"),
        "shr" => format!("return ({t})(a >> n);"),
        "rotl" => format!("{carrier} u = ({ut})a; return ({t})({ut})((u << n) | (u >> (({bits} - n) % {bits})));"),
        _ => format!("{carrier} u = ({ut})a; return ({t})({ut})((u >> n) | (u << (({bits} - n) % {bits})));"),
    };
    let guard = if checked { format!("if ({neg}n >= {bits}) {} ", trap(uses, 1, " 0")) } else { String::new() };
    uses.p111_helpers.insert(format!("static inline {t} {name}({t} a, {ct} n) {{ {guard}{body} }}"));
    name
}

/// Register a portable width-specific bit counter.
// @sace-calls c_width_suffix
// @sace-calls c_width_type
// @sace-calls unsigned_width
pub fn popcount_helper(uses: &mut CUses, op: sal_mir::mir::BitCount, w: IntWidth) -> String {
    use sal_mir::mir::BitCount;
    let (t, ut) = (c_width_type(w), c_width_type(unsigned_width(w)));
    let bits = w.bit_width();
    let carrier = if bits == 128 { ut } else { "uint64_t" };
    let (stem, body) = match op {
        BitCount::Ones => ("popcnt", "while (u) { u &= u - 1; c++; }".to_string()),
        BitCount::Leading => ("clz", format!("while (c < {bits} && !(u & (({carrier})1 << ({bits} - 1)))) {{ u <<= 1; c++; }}")),
        BitCount::Trailing => ("ctz", format!("while (c < {bits} && !(u & 1)) {{ u >>= 1; c++; }}")),
    };
    let name = format!("sal_{stem}_{}", c_width_suffix(w));
    uses.p111_helpers.insert(format!(
        "static inline int64_t {name}({t} a) {{ {carrier} u = ({ut})a; int64_t c = 0; {body} return c; }}"
    ));
    name
}

/// Registers the index check for a count width: traps unless `0 <= i < n`.
// @sace-calls c_width_suffix
// @sace-calls c_width_type
// @sace-calls trap
pub fn index_helper(uses: &mut CUses, cw: IntWidth) -> String {
    let name = format!("sal_idx_{}", c_width_suffix(cw));
    let ct = c_width_type(cw);
    let neg = if cw.is_signed() { "i < 0 || " } else { "" };
    let oob = trap(uses, 5, " 0");
    uses.p111_helpers.insert(format!(
        "static inline uint64_t {name}({ct} i, uint64_t n) {{ if ({neg}(uint64_t)i >= n) {oob} return (uint64_t)i; }}"
    ));
    name
}

/// `Decimal` `+ - * == != < <= > >=` (exact `Decimal128`; arithmetic traps on overflow).
pub fn dec_binary(op: BinOp, l: &str, r: &str, uses: &mut CUses) -> Result<String, EmitError> {
    uses.uses_decimal = true;
    Ok(match op {
        BinOp::Add => format!("sal_dec_add({l}, {r})"),
        BinOp::Sub => format!("sal_dec_sub({l}, {r})"),
        BinOp::Mul => format!("sal_dec_mul({l}, {r})"),
        BinOp::Eq => format!("sal_dec_eq({l}, {r})"),
        BinOp::Ne => format!("(!sal_dec_eq({l}, {r}))"),
        BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => format!("(sal_dec_cmp({l}, {r}) {op} 0)"),
        _ => return Err(unsupported(TARGET, format!("Decimal `{op}`"))),
    })
}

/// `String` `==` / `!=` / `<` / `<=` / `>` / `>=`: `strcmp` orders by unsigned bytes, i.e.
/// UTF-8 byte-lexicographic order.
pub fn str_compare(op: BinOp, l: &str, r: &str, uses: &mut CUses) -> Result<String, EmitError> {
    if !matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
        return Err(unsupported(TARGET, format!("String operator `{op}`")));
    }
    uses.uses_memcpy = true;
    Ok(format!("(strcmp({l}, {r}) {op} 0)"))
}

/// Checked conversion of rendered `inner` from `src` to `dst`.
// @sace-calls c_width_suffix
// @sace-calls c_width_type
pub fn cast(src: &MirType, dst: &MirType, inner: &str, uses: &mut CUses) -> Result<(String, bool), EmitError> {
    let float = |t: &MirType| matches!(t, MirType::Float32 | MirType::Float64);
    let fname = |t: &MirType| if *t == MirType::Float32 { ("f32", "float") } else { ("f64", "double") };
    if *src == MirType::Decimal || *dst == MirType::Decimal {
        uses.uses_decimal = true;
    }
    Ok(match (src, dst) {
        _ if src == dst => (inner.to_string(), false),
        (MirType::Int(s), MirType::Int(d)) if IntWidth::can_widen(*s, *d) => {
            (format!("({})({inner})", c_width_type(*d)), false)
        }
        (MirType::Int(s), MirType::Int(d)) => {
            uses.int_casts.insert((*s, *d));
            (format!("sal_cast_{}_{}({inner})", c_width_suffix(*s), c_width_suffix(*d)), true)
        }
        (MirType::Bool, MirType::Int(d)) => (format!("({})({inner})", c_width_type(*d)), false),
        (MirType::Int(_), MirType::Bool) => (format!("(({inner}) != 0)"), false),
        (s, MirType::Int(d)) if float(s) => {
            uses.float_to_int.insert((*s == MirType::Float32, *d));
            (format!("sal_{}_to_{}({inner})", fname(s).0, c_width_suffix(*d)), true)
        }
        (MirType::Int(_) | MirType::Float32 | MirType::Float64, d) if float(d) => (format!("({})({inner})", fname(d).1), false),
        (MirType::Int(s), MirType::Decimal) => {
            let (f, t) = if s.is_signed() { ("i64", "int64_t") } else { ("u64", "uint64_t") };
            (format!("sal_dec_from_{f}(({t})({inner}))"), true)
        }
        (s, MirType::Decimal) if float(s) => {
            uses.uses_dec_from_f64 = true;
            (format!("sal_dec_from_f64((double)({inner}))"), true)
        }
        (MirType::Decimal, MirType::Int(d)) => {
            let (wide, f) = if d.is_signed() { (IntWidth::Int64, "i64") } else { (IntWidth::UInt64, "u64") };
            if *d == wide {
                (format!("sal_dec_to_{f}({inner})"), true)
            } else {
                uses.int_casts.insert((wide, *d));
                (format!("sal_cast_{f}_{}(sal_dec_to_{f}({inner}))", c_width_suffix(*d)), true)
            }
        }
        (MirType::Decimal, MirType::Float32) => (format!("((float)sal_dec_to_f64({inner}))"), true),
        (MirType::Decimal, MirType::Float64) => (format!("sal_dec_to_f64({inner})"), true),
        _ => return Err(unsupported(TARGET, format!("cast from `{src:?}` to `{dst:?}`"))),
    })
}

/// The `sal_rt_*` builtins C11 lowers natively: `Decimal128` constructors and accessors, and
/// the UTF-8 text builtins over NUL-terminated `const char *` (`<string.h>` via `uses_memcpy`).
// @sace-calls trap
pub fn runtime(symbol: &str, args: &[String], uses: &mut CUses) -> Result<(String, bool), EmitError> {
    if symbol.starts_with("sal_rt_dec_") {
        uses.uses_decimal = true;
    } else {
        uses.uses_memcpy = true;
    }
    Ok(match (symbol, args) {
        ("sal_rt_dec_from_int", [a]) => (format!("sal_dec_from_i64({a})"), true),
        ("sal_rt_dec_from_scaled", [m, s]) => (format!("sal_dec_from_scaled({m}, {s})"), true),
        ("sal_rt_dec_add", [a, b]) => (format!("sal_dec_add({a}, {b})"), true),
        ("sal_rt_dec_sub", [a, b]) => (format!("sal_dec_sub({a}, {b})"), true),
        ("sal_rt_dec_mul", [a, b]) => (format!("sal_dec_mul({a}, {b})"), true),
        ("sal_rt_dec_eq", [a, b]) => (format!("sal_dec_eq({a}, {b})"), true),
        ("sal_rt_dec_lt", [a, b]) => (format!("(sal_dec_cmp({a}, {b}) < 0)"), true),
        ("sal_rt_dec_mantissa", [d]) => (format!("sal_dec_mantissa({d})"), true),
        ("sal_rt_dec_scale", [d]) => (format!("sal_dec_scale({d})"), true),
        ("sal_rt_str_eq", [a, b]) => (format!("(strcmp({a}, {b}) == 0)"), false),
        ("sal_rt_str_len", [s]) => (format!("((int64_t)strlen({s}))"), false),
        ("sal_rt_str_byte_at", [s, i]) => {
            let fail = trap(uses, 5, " 0");
            uses.p111_helpers.insert(format!(
                "static inline int64_t sal_str_byte_at(const char *s, int64_t i) {{ if (i < 0 || (uint64_t)i >= (uint64_t)strlen(s)) {fail} return (int64_t)(unsigned char)s[i]; }}"
            ));
            (format!("sal_str_byte_at({s}, (int64_t)({i}))"), true)
        }
        _ => return Err(unsupported(TARGET, format!("runtime builtin `{symbol}` with {} operand(s)", args.len()))),
    })
}

/// `asSlice` / `subSlice` / `sliceGet` / `sliceLength` over C11 view structs (`arg_tys`: the
/// operand types; `ops`: the rendered operands).
// @sace-calls c_type
// @sace-calls render_view
pub fn view(op: ViewOp, arg_tys: &[MirType], ops: &[String], uses: &mut CUses) -> Result<(String, bool), EmitError> {
    if !matches!(op, ViewOp::AsSlice | ViewOp::SubSlice | ViewOp::SliceGet | ViewOp::SliceLength) {
        return Err(unsupported(TARGET, "StrSlice views"));
    }
    let (view_ty, len) = match (op, arg_tys.first()) {
        (ViewOp::AsSlice, Some(MirType::Array(elem, len))) => (MirType::Slice(elem.clone()), *len),
        (ViewOp::AsSlice, other) => return Err(unsupported(TARGET, format!("`asSlice` over `{other:?}`"))),
        (_, Some(ty)) => (ty.clone(), 0),
        (_, None) => return Err(unsupported(TARGET, format!("`{op:?}` without operands"))),
    };
    let name = c_type(&view_ty, uses)?;
    let code = render_view(TARGET, op, ops, &name, len)
        .ok_or_else(|| unsupported(TARGET, format!("`{op:?}` with {} operand(s)", ops.len())))?;
    Ok((code, matches!(op, ViewOp::SubSlice | ViewOp::SliceGet)))
}
