//! `TrapCode`: the single authority for SAL's six runtime fault codes. Every backend traps with
//! one of these codes (the `TRAP_*` constants of [`crate::mir`] are its `u8` values), the native
//! runtime records the exact code of a failed `sal_rt_*` builtin in its sticky error flag, and
//! every user-facing trap name or message (JIT errors, `sal test` laws, the Rust / Swift /
//! Kotlin emitters) and every obligation-site kind of a `TrapIf` is derived from it here.

use crate::mir::{SiteKind, TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST, TRAP_CONTRACT, TRAP_DIV_ZERO, TRAP_OVERFLOW};

/// A SAL runtime fault, with its stable `TRAP_*` code as the discriminant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TrapCode {
    /// Checked integer overflow (signed `MIN / -1` and `MIN % -1` included), shift / rotate
    /// counts, and runtime arithmetic or stale-handle errors.
    Overflow = 1,
    /// Integer division or remainder by zero.
    DivZero = 2,
    /// Out-of-range, NaN or infinite checked casts (`Decimal` conversions included).
    Cast = 3,
    /// A failed `requires` / `ensures` / loop clause.
    Contract = 4,
    /// An out-of-bounds array, view, container or text index.
    Bounds = 5,
    /// A failed `assert` / `assertEq`.
    Assert = 6,
}

const _: () = assert!(
    TrapCode::Overflow.code() == TRAP_OVERFLOW
        && TrapCode::DivZero.code() == TRAP_DIV_ZERO
        && TrapCode::Cast.code() == TRAP_CAST
        && TrapCode::Contract.code() == TRAP_CONTRACT
        && TrapCode::Bounds.code() == TRAP_BOUNDS
        && TrapCode::Assert.code() == TRAP_ASSERT,
    "TrapCode discriminants must equal the MIR TRAP_* codes"
);

impl TrapCode {
    /// Every trap code, in code order.
    pub const ALL: [Self; 6] = [Self::Overflow, Self::DivZero, Self::Cast, Self::Contract, Self::Bounds, Self::Assert];

    /// The trap of `TRAP_*` code `code` (`None` for `0`, "no trap", and any unknown code).
    #[must_use]
    pub const fn from_u8(code: u8) -> Option<Self> {
        match code {
            TRAP_OVERFLOW => Some(Self::Overflow),
            TRAP_DIV_ZERO => Some(Self::DivZero),
            TRAP_CAST => Some(Self::Cast),
            TRAP_CONTRACT => Some(Self::Contract),
            TRAP_BOUNDS => Some(Self::Bounds),
            TRAP_ASSERT => Some(Self::Assert),
            _ => None,
        }
    }

    /// The `TRAP_*` code (`1..=6`).
    #[must_use]
    pub const fn code(self) -> u8 {
        self as u8
    }

    /// Alias of [`Self::code`] kept for [`crate::fir::FaultKind`] callers.
    #[must_use]
    pub const fn trap_code(self) -> u8 {
        self.code()
    }

    /// The fault raised at an obligation site of `kind`.
    #[must_use]
    pub const fn of_site(kind: SiteKind) -> Self {
        match kind {
            SiteKind::DivZero | SiteKind::RemZero => Self::DivZero,
            SiteKind::CastOverflow => Self::Cast,
            SiteKind::ArrayBounds | SiteKind::SliceBounds => Self::Bounds,
            SiteKind::Requires | SiteKind::Ensures | SiteKind::Contract => Self::Contract,
            SiteKind::Assert => Self::Assert,
            _ => Self::Overflow,
        }
    }

    /// Short fault name of JIT traps and `-g` trap locations (`overflow`, `index out of bounds`).
    #[must_use]
    pub const fn short_name(self) -> &'static str {
        match self {
            Self::Overflow => "overflow",
            Self::DivZero => "division by zero",
            Self::Cast => "cast out of range",
            Self::Contract => "contract violated",
            Self::Bounds => "index out of bounds",
            Self::Assert => "assertion failed",
        }
    }

    /// Canonical trap message of the source emitters (Rust `sal: <message>`, Swift / Kotlin
    /// `SAL <message>`) and of `sal test` law failures.
    #[must_use]
    pub const fn message(self) -> &'static str {
        match self {
            Self::Overflow => "integer overflow",
            Self::DivZero => "division by zero",
            Self::Cast => "cast out of range",
            Self::Contract => "contract violation",
            Self::Bounds => "index out of bounds",
            Self::Assert => "assertion failed",
        }
    }

    /// The obligation-site kind of a `TrapIf` that traps with this code.
    #[must_use]
    pub const fn site_kind(self) -> SiteKind {
        match self {
            Self::Overflow => SiteKind::Overflow,
            Self::DivZero => SiteKind::DivZero,
            Self::Cast => SiteKind::CastOverflow,
            Self::Contract => SiteKind::Contract,
            Self::Bounds => SiteKind::ArrayBounds,
            Self::Assert => SiteKind::Assert,
        }
    }

    /// `true` for a fault of the program's own logic (a contract or an assertion) rather than an
    /// arithmetic, conversion or indexing fault.
    #[must_use]
    pub const fn is_logic_fault(self) -> bool {
        matches!(self, Self::Contract | Self::Assert)
    }
}

#[cfg(test)]
mod tests {
    use super::TrapCode;
    use crate::mir::{SiteKind, is_trap_code};

    #[test]
    fn codes_round_trip_and_cover_every_mir_trap_code() {
        for (i, trap) in TrapCode::ALL.into_iter().enumerate() {
            assert_eq!(usize::from(trap.code()), i + 1, "{trap:?}");
            assert_eq!(trap.trap_code(), trap.code());
            assert_eq!(TrapCode::from_u8(trap.code()), Some(trap));
            assert_eq!(TrapCode::of_site(trap.site_kind()), trap);
        }
        for code in 0..=u8::MAX {
            assert_eq!(TrapCode::from_u8(code).is_some(), is_trap_code(code), "code {code}");
        }
    }

    #[test]
    fn names_kinds_and_logic_faults() {
        assert_eq!(TrapCode::Bounds.short_name(), "index out of bounds");
        assert_eq!(TrapCode::Overflow.site_kind(), SiteKind::Overflow);
        let logic: Vec<TrapCode> = TrapCode::ALL.into_iter().filter(|t| t.is_logic_fault()).collect();
        assert_eq!(logic, [TrapCode::Contract, TrapCode::Assert]);
        assert!(TrapCode::ALL.iter().all(|t| !t.short_name().is_empty() && !t.message().is_empty()));
    }
}
