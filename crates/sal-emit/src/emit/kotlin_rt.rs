//! Kotlin/JVM runtime helpers prepended to every emitted module that has functions: checked
//! integer arithmetic for every width (traps throw `ArithmeticException`), checked casts, and
//! the exact `Decimal128` helpers over `java.math.BigDecimal` (34 significant digits, scale
//! `0..=28`, normalized trailing zeros).

#![forbid(unsafe_code)]

/// Checked integer arithmetic for every width plus the checked int / float casts.
const KT_ARITH_RT: &str = include_str!("rt/kotlin_arith.kt");

/// The exact `Decimal128` helpers over `java.math.BigDecimal`.
const KT_DECIMAL_RT: &str = include_str!("rt/kotlin_decimal.kt");

/// Both blobs drop their trailing blank line in `rt/`; it is pushed back here.
pub(super) fn emit_kt_arith_rt(out: &mut String) {
    out.push_str(KT_ARITH_RT);
    out.push_str("\n\n");
}

pub(super) fn emit_kt_decimal_rt(out: &mut String) {
    out.push_str(KT_DECIMAL_RT);
    out.push('\n');
}
