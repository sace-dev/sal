//! Checked fixed-width hardware integers (`Int8`..`Int64`, `UInt8`..`UInt64`)
//! and exact base-10 `Decimal128` arithmetic matching `SAL.Numeric`.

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
}

pub mod wide;
