//! Checked fixed-width hardware integers (`Int8`..`Int64`, `UInt8`..`UInt64`)
//! and exact base-10 `Decimal128` arithmetic matching `SAL.Numeric`, plus the single authority
//! for checked float / `Decimal` -> integer cast bounds (including `Int128` / `UInt128`).

mod decimal;

pub use decimal::{DEC_MAX_COEFF, DEC_MAX_DIGITS, DEC_MAX_SCALE, Decimal128};
use thiserror::Error;

/// Arithmetic failure modes matching `SAL.Numeric.ArithError`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Error)]
pub enum ArithError {
    #[error("arithmetic overflow")]
    Overflow,
    #[error("arithmetic underflow")]
    Underflow,
    #[error("division by zero")]
    DivByZero,
    #[error("value out of range")]
    OutOfRange,
    #[error("decimal scale overflow")]
    ScaleOverflow,
}

/// Portable fixed-width hardware integer widths matching `SAL.Numeric.IntWidth`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum IntWidth {
    Int8,
    Int16,
    Int32,
    Int64,
    UInt8,
    UInt16,
    UInt32,
    UInt64,
    Int128,
    UInt128,
}

impl IntWidth {
    /// Map canonical SAL integer type names (`Int` = `Int64`) to `IntWidth`.
    #[must_use]
    pub fn from_type_name(name: &str) -> Option<Self> {
        match name {
            "Int8" => Some(Self::Int8),
            "Int16" => Some(Self::Int16),
            "Int32" => Some(Self::Int32),
            "Int" | "Int64" => Some(Self::Int64),
            "UInt8" => Some(Self::UInt8),
            "UInt16" => Some(Self::UInt16),
            "UInt32" => Some(Self::UInt32),
            "UInt64" => Some(Self::UInt64),
            "Int128" => Some(Self::Int128),
            "UInt128" => Some(Self::UInt128),
            _ => None,
        }
    }

    /// Canonical SAL type name for this integer width (`Int64` is `"Int"`).
    #[must_use]
    pub const fn type_name(self) -> &'static str {
        match self {
            Self::Int8 => "Int8",
            Self::Int16 => "Int16",
            Self::Int32 => "Int32",
            Self::Int64 => "Int",
            Self::UInt8 => "UInt8",
            Self::UInt16 => "UInt16",
            Self::UInt32 => "UInt32",
            Self::UInt64 => "UInt64",
            Self::Int128 => "Int128",
            Self::UInt128 => "UInt128",
        }
    }

    #[must_use]
    pub const fn is_signed(self) -> bool {
        matches!(self, Self::Int8 | Self::Int16 | Self::Int32 | Self::Int64 | Self::Int128)
    }

    #[must_use]
    pub const fn bit_width(self) -> u32 {
        match self {
            Self::Int8 | Self::UInt8 => 8,
            Self::Int16 | Self::UInt16 => 16,
            Self::Int32 | Self::UInt32 => 32,
            Self::Int64 | Self::UInt64 => 64,
            Self::Int128 | Self::UInt128 => 128,
        }
    }

    #[must_use]
    pub const fn min_val(self) -> i128 {
        match self {
            Self::Int8 => -128,
            Self::Int16 => -32_768,
            Self::Int32 => -2_147_483_648,
            Self::Int64 => -9_223_372_036_854_775_808,
            Self::UInt8 | Self::UInt16 | Self::UInt32 | Self::UInt64 | Self::UInt128 => 0,
            Self::Int128 => i128::MIN,
        }
    }

    /// Largest representable value in the signed i128 literal carrier.
    /// Mathematical ranges (notably UInt128) must use the full bit width.
    #[must_use]
    pub const fn max_val(self) -> i128 {
        match self {
            Self::Int8 => 127,
            Self::Int16 => 32_767,
            Self::Int32 => 2_147_483_647,
            Self::Int64 => 9_223_372_036_854_775_807,
            Self::UInt8 => 255,
            Self::UInt16 => 65_535,
            Self::UInt32 => 4_294_967_295,
            Self::UInt64 => 18_446_744_073_709_551_615,
            Self::Int128 | Self::UInt128 => i128::MAX,
        }
    }

    #[must_use]
    pub const fn in_range(self, v: i128) -> bool {
        v >= self.min_val() && v <= self.max_val()
    }

    /// Lossless widening relation matching `SAL.Numeric.CanWiden`.
    #[must_use]
    pub const fn can_widen(src: Self, dst: Self) -> bool {
        if src.is_signed() == dst.is_signed() {
            src.bit_width() <= dst.bit_width()
        } else {
            dst.is_signed() && src.bit_width() < dst.bit_width()
        }
    }

    const fn check_arith(self, v: i128) -> Result<i128, ArithError> {
        if self.in_range(v) {
            Ok(v)
        } else {
            Err(ArithError::Overflow)
        }
    }

    pub fn checked_add(self, a: i128, b: i128) -> Result<i128, ArithError> {
        let sum = a.checked_add(b).ok_or(ArithError::Overflow)?;
        self.check_arith(sum)
    }

    pub fn checked_sub(self, a: i128, b: i128) -> Result<i128, ArithError> {
        let diff = a.checked_sub(b).ok_or(ArithError::Overflow)?;
        self.check_arith(diff)
    }

    pub fn checked_mul(self, a: i128, b: i128) -> Result<i128, ArithError> {
        let prod = a.checked_mul(b).ok_or(ArithError::Overflow)?;
        self.check_arith(prod)
    }

    pub fn checked_div(self, a: i128, b: i128) -> Result<i128, ArithError> {
        if b == 0 {
            return Err(ArithError::DivByZero);
        }
        if self.is_signed() && a == self.min_val() && b == -1 {
            return Err(ArithError::Overflow);
        }
        let quot = a.checked_div(b).ok_or(ArithError::Overflow)?;
        self.check_arith(quot)
    }

    pub fn checked_rem(self, a: i128, b: i128) -> Result<i128, ArithError> {
        if b == 0 {
            return Err(ArithError::DivByZero);
        }
        if self.is_signed() && a == self.min_val() && b == -1 {
            return Err(ArithError::Overflow);
        }
        let rem = a.checked_rem(b).ok_or(ArithError::Overflow)?;
        self.check_arith(rem)
    }

    /// Lossless widen from `self` into `dst` (fails if `!can_widen` or `v` out of `self` range).
    pub fn widen(self, dst: Self, v: i128) -> Result<i128, ArithError> {
        if Self::can_widen(self, dst) && self.in_range(v) {
            Ok(v)
        } else {
            Err(ArithError::OutOfRange)
        }
    }

    /// Checked narrow into `self` (rejects values outside `[self.min_val(), self.max_val()]`).
    pub fn narrow(self, v: i128) -> Result<i128, ArithError> {
        if self.in_range(v) {
            Ok(v)
        } else {
            Err(ArithError::OutOfRange)
        }
    }

    /// Largest value of the full mathematical range: `u128::MAX` for `UInt128`, whose
    /// [`IntWidth::max_val`] the signed `i128` carrier caps at `i128::MAX`.
    #[must_use]
    pub const fn max_u128(self) -> u128 {
        if matches!(self, Self::UInt128) { u128::MAX } else { self.max_val().cast_unsigned() }
    }
}

/// Exact validity window of a checked float -> integer cast, the single authority for the JIT,
/// LLVM and the reference interpreter: `v` converts iff `v > lo` (`v >= lo` when
/// `lo_inclusive`) and `v < hi`, so NaN and both infinities always trap. Every bound is exactly
/// representable, and a fraction in `(-1, 0)` truncates to `0` for unsigned targets.
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct FloatIntBounds<F> {
    pub lo_inclusive: bool,
    pub lo: F,
    pub hi: F,
}

impl<F: PartialOrd + Copy> FloatIntBounds<F> {
    /// `true` iff the truncation of `v` fits the target width.
    #[must_use]
    pub fn admits(self, v: F) -> bool {
        (if self.lo_inclusive { v >= self.lo } else { v > self.lo }) && v < self.hi
    }
}

/// [`FloatIntBounds`] of a checked `Float32` -> `w` cast.
#[must_use]
pub fn float_to_int_bounds_f32(w: IntWidth) -> FloatIntBounds<f32> {
    let (lo_inclusive, lo, hi) = match w {
        IntWidth::Int8 => (false, -129.0, 128.0),
        IntWidth::Int16 => (false, -32_769.0, 32_768.0),
        IntWidth::Int32 => (true, -2_147_483_648.0, 2_147_483_648.0),
        IntWidth::Int64 => (true, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0),
        IntWidth::Int128 => (true, -2_f32.powi(127), 2_f32.powi(127)),
        IntWidth::UInt8 => (false, -1.0, 256.0),
        IntWidth::UInt16 => (false, -1.0, 65_536.0),
        IntWidth::UInt32 => (false, -1.0, 4_294_967_296.0),
        IntWidth::UInt64 => (false, -1.0, 18_446_744_073_709_551_616.0),
        // Every finite `Float32` lies below `2^128`.
        IntWidth::UInt128 => (false, -1.0, f32::INFINITY),
    };
    FloatIntBounds { lo_inclusive, lo, hi }
}

/// [`FloatIntBounds`] of a checked `Float64` -> `w` cast.
#[must_use]
pub fn float_to_int_bounds_f64(w: IntWidth) -> FloatIntBounds<f64> {
    let (lo_inclusive, lo, hi) = match w {
        IntWidth::Int8 => (false, -129.0, 128.0),
        IntWidth::Int16 => (false, -32_769.0, 32_768.0),
        IntWidth::Int32 => (false, -2_147_483_649.0, 2_147_483_648.0),
        IntWidth::Int64 => (true, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0),
        IntWidth::Int128 => (true, -2_f64.powi(127), 2_f64.powi(127)),
        IntWidth::UInt8 => (false, -1.0, 256.0),
        IntWidth::UInt16 => (false, -1.0, 65_536.0),
        IntWidth::UInt32 => (false, -1.0, 4_294_967_296.0),
        IntWidth::UInt64 => (false, -1.0, 18_446_744_073_709_551_616.0),
        IntWidth::UInt128 => (false, -1.0, 2_f64.powi(128)),
    };
    FloatIntBounds { lo_inclusive, lo, hi }
}

// @sace-calls float_to_int_bounds_f64
// @sace-calls admits
/// Checked truncating `Float64` -> `w` cast in the `i128` carrier: `Err(OutOfRange)` exactly
/// where the backends trap, and for `UInt128` values in `[2^127, 2^128)` (see
/// [`checked_f64_to_u128`]).
#[allow(clippy::cast_possible_truncation)]
pub fn checked_f64_to_i128(v: f64, w: IntWidth) -> Result<i128, ArithError> {
    if float_to_int_bounds_f64(w).admits(v) && v < 2_f64.powi(127) { Ok(v as i128) } else { Err(ArithError::OutOfRange) }
}

// @sace-calls float_to_int_bounds_f32
// @sace-calls admits
/// [`checked_f64_to_i128`] for `Float32` sources.
#[allow(clippy::cast_possible_truncation)]
pub fn checked_f32_to_i128(v: f32, w: IntWidth) -> Result<i128, ArithError> {
    if float_to_int_bounds_f32(w).admits(v) && v < 2_f32.powi(127) { Ok(v as i128) } else { Err(ArithError::OutOfRange) }
}

// @sace-calls float_to_int_bounds_f64
// @sace-calls admits
// @sace-calls max_u128
/// Checked truncating `Float64` -> unsigned `w` cast in the `u128` carrier, covering all of
/// `UInt128` (`[2^127, 2^128)` included); a signed `w` is `Err(OutOfRange)`.
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
pub fn checked_f64_to_u128(v: f64, w: IntWidth) -> Result<u128, ArithError> {
    let n = (!w.is_signed() && float_to_int_bounds_f64(w).admits(v)).then_some(v as u128);
    n.filter(|n| *n <= w.max_u128()).ok_or(ArithError::OutOfRange)
}

// @sace-calls float_to_int_bounds_f32
// @sace-calls admits
// @sace-calls max_u128
/// [`checked_f64_to_u128`] for `Float32` sources.
#[allow(clippy::cast_possible_truncation, clippy::cast_sign_loss)]
pub fn checked_f32_to_u128(v: f32, w: IntWidth) -> Result<u128, ArithError> {
    let n = (!w.is_signed() && float_to_int_bounds_f32(w).admits(v)).then_some(v as u128);
    n.filter(|n| *n <= w.max_u128()).ok_or(ArithError::OutOfRange)
}

// @sace-calls to_i64_checked
// @sace-calls to_u64_checked
// @sace-calls narrow
/// Checked `Decimal` -> `w` cast as every backend runs it: truncate toward zero through the
/// runtime's `i64` (signed `w`) or `u64` (unsigned `w`) carrier, then narrow into `w`, so the
/// `Int128` / `UInt128` targets share that 64-bit range.
pub fn checked_decimal_to_int(d: Decimal128, w: IntWidth) -> Result<i128, ArithError> {
    let wide = if w.is_signed() { i128::from(d.to_i64_checked()?) } else { i128::from(d.to_u64_checked()?) };
    w.narrow(wide)
}

pub mod wide;

#[cfg(test)]
mod tests {
    use super::{Decimal128, IntWidth, checked_decimal_to_int, checked_f32_to_i128, checked_f32_to_u128, checked_f64_to_i128, checked_f64_to_u128};

    // @sace-calls checked_f64_to_i128
    // @sace-calls checked_f32_to_i128
    // @sace-calls checked_f64_to_u128
    // @sace-calls checked_f32_to_u128
    #[test]
    #[allow(clippy::cast_possible_truncation)]
    fn float_casts_trap_outside_the_128_bit_ranges() {
        let top = 2_f64.powi(127);
        assert_eq!(checked_f64_to_i128(-top, IntWidth::Int128), Ok(i128::MIN));
        for bad in [top, 1e40, -1e40, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
            assert!(checked_f64_to_i128(bad, IntWidth::Int128).is_err(), "{bad}");
            assert!(checked_f32_to_i128(bad as f32, IntWidth::Int128).is_err(), "{bad}");
        }
        assert_eq!(checked_f64_to_u128(top, IntWidth::UInt128), Ok(1 << 127));
        assert_eq!(checked_f64_to_u128(2_f64.powi(128) - 2_f64.powi(75), IntWidth::UInt128), Ok(u128::MAX - (1 << 75) + 1));
        assert_eq!(checked_f32_to_u128(f32::MAX, IntWidth::UInt128).map(|n| n >> 104), Ok(0x00ff_ffff));
        assert_eq!((checked_f64_to_u128(-0.5, IntWidth::UInt128), checked_f64_to_i128(-0.5, IntWidth::UInt8)), (Ok(0), Ok(0)));
        for bad in [2_f64.powi(128), -1.0, f64::NAN, f64::INFINITY] {
            assert!(checked_f64_to_u128(bad, IntWidth::UInt128).is_err(), "{bad}");
        }
        assert!(checked_f64_to_u128(1.0, IntWidth::Int128).is_err());
        assert!(checked_f64_to_i128(top, IntWidth::UInt128).is_err());
        assert_eq!(checked_f32_to_i128(-128.75, IntWidth::Int8), Ok(-128));
        assert!(checked_f32_to_i128(128.0, IntWidth::Int8).is_err());
        assert_eq!(IntWidth::UInt128.max_u128(), u128::MAX);
        assert_eq!(IntWidth::UInt64.max_u128(), u128::from(u64::MAX));
        for w in [
            IntWidth::Int8, IntWidth::Int16, IntWidth::Int32, IntWidth::Int64, IntWidth::Int128,
            IntWidth::UInt8, IntWidth::UInt16, IntWidth::UInt32, IntWidth::UInt64, IntWidth::UInt128,
        ] {
            assert_eq!(IntWidth::from_type_name(w.type_name()), Some(w));
        }
    }

    // @sace-calls checked_decimal_to_int
    #[test]
    fn decimal_casts_share_the_runtime_64_bit_carrier() {
        let dec = |m: i128, s: u8| Decimal128::from_scaled(m, s).unwrap_or(Decimal128::from_int(0));
        assert_eq!(checked_decimal_to_int(dec(-12_345, 2), IntWidth::Int128), Ok(-123));
        assert_eq!(checked_decimal_to_int(dec(i128::from(u64::MAX), 0), IntWidth::UInt128), Ok(i128::from(u64::MAX)));
        assert!(checked_decimal_to_int(dec(i128::from(i64::MAX) + 1, 0), IntWidth::Int128).is_err());
        assert!(checked_decimal_to_int(dec(-1, 0), IntWidth::UInt128).is_err());
        assert!(checked_decimal_to_int(dec(300, 0), IntWidth::UInt8).is_err());
    }
}
