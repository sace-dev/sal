//! `SAL-MIR` type queries: storage classes, aggregate sizes, `Decimal` and `Own` reachability
//! (what a value must keep alive or release), and the borrowed-view operations.
//!
//! Views are three 8-byte words (`VIEW_BYTES`): a `Slice<T>` is `{base, len, list}` where
//! `list == 0` means `base` is the address of element 0 of an inline array and otherwise
//! `list` is a `List` handle and `base` the first list index; a `StrSlice` is
//! `{string handle, start, len}`. Neither ever allocates.

use super::{MirChoice, MirExtern, MirField, MirFunction, MirModule, MirRecord, MirType, ScalarRepr};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Byte size of a `Slice<T>` / `StrSlice` view.
pub const VIEW_BYTES: u32 = 24;

/// Zero-allocation view operation of [`super::MirExprKind::View`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ViewOp {
    /// `asSlice(array | list)`.
    AsSlice,
    /// `subSlice(s, start, stop)`: traps unless `0 <= start <= stop <= len`.
    SubSlice,
    /// `sliceGet(s, i)`: traps unless `0 <= i < len`.
    SliceGet,
    SliceLength,
    /// `asStrSlice(text)`.
    AsStrSlice,
    /// `strSubSlice(v, start, stop)`: traps unless `0 <= start <= stop <= len`.
    StrSubSlice,
    /// `strSliceByteAt(v, i)`: traps unless `0 <= i < len`.
    StrByteAt,
    StrLength,
    /// `strSliceEquals(a, b)`: byte-wise equality.
    StrEquals,
}

impl ViewOp {
    /// The view operation implementing builtin `name`.
    #[must_use]
    pub fn from_builtin(name: &str) -> Option<Self> {
        Some(match name {
            "asSlice" | "asEditSlice" => Self::AsSlice,
            "subSlice" | "subSliceEdit" => Self::SubSlice,
            "sliceGet" => Self::SliceGet,
            "sliceLength" => Self::SliceLength,
            "asStrSlice" => Self::AsStrSlice,
            "strSubSlice" => Self::StrSubSlice,
            "strSliceByteAt" => Self::StrByteAt,
            "strSliceLength" => Self::StrLength,
            "strSliceEquals" => Self::StrEquals,
            _ => return None,
        })
    }

    /// Result type of this operation over operands of types `args` (`None` if ill-typed).
    /// Positions are `Int`, except `sliceGet` / `strSliceByteAt` indices (`Int` / `Int32` /
    /// `UInt32`); `asSlice` takes an inline `Array<T, N>` or a typed `List<T>`.
    #[must_use]
    pub fn result_type(self, args: &[MirType]) -> Option<MirType> {
        const INT: MirType = MirType::Int(IntWidth::Int64);
        let index = |t: &MirType| matches!(t, MirType::Int(IntWidth::Int64 | IntWidth::Int32 | IntWidth::UInt32));
        Some(match (self, args) {
            (Self::AsSlice, [MirType::Array(elem, _)]) => MirType::Slice(elem.clone()),
            (Self::AsSlice, [MirType::Container(fam, elems)]) if fam == "List" => match elems.as_slice() {
                [elem] => MirType::Slice(Box::new(elem.clone())),
                _ => return None,
            },
            (Self::SubSlice, [s @ MirType::Slice(_), a, b]) if *a == INT && *b == INT => s.clone(),
            (Self::SliceGet, [MirType::Slice(elem), i]) if index(i) => (**elem).clone(),
            (Self::SliceLength, [MirType::Slice(_)]) | (Self::StrLength, [MirType::StrSlice]) => INT,
            (Self::AsStrSlice, [MirType::String]) => MirType::StrSlice,
            (Self::StrSubSlice, [MirType::StrSlice, a, b]) if *a == INT && *b == INT => MirType::StrSlice,
            (Self::StrByteAt, [MirType::StrSlice, i]) if index(i) => INT,
            (Self::StrEquals, [MirType::StrSlice, MirType::StrSlice]) => MirType::Bool,
            _ => return None,
        })
    }
}

impl MirType {
    /// `true` for by-reference `Record` / `Choice` / `Array` aggregates and the views.
    #[must_use]
    pub fn is_aggregate(&self) -> bool {
        matches!(self, Self::Record(_) | Self::Choice(_) | Self::Array(..) | Self::Slice(_) | Self::StrSlice)
    }

    /// `true` if a value of this type travels as one 64-bit runtime word (an `Own` payload
    /// word, `widen_i64` / `narrow_i64`): every scalar except `Int128` / `UInt128` (two words,
    /// low then high), never an aggregate.
    #[must_use]
    pub fn fits_word64(&self) -> bool {
        !self.is_aggregate() && !matches!(self, Self::Int(IntWidth::Int128 | IntWidth::UInt128))
    }

    /// Fixed-width integer width, if this is an `Int8`..`UInt64` type.
    #[must_use]
    pub fn int_width(&self) -> Option<IntWidth> {
        match self {
            Self::Int(w) => Some(*w),
            _ => None,
        }
    }

    /// Register storage class (`None` for aggregates). Bools and handles are 64-bit words.
    #[must_use]
    pub fn scalar_repr(&self) -> Option<ScalarRepr> {
        match self {
            Self::Int(IntWidth::Int8 | IntWidth::UInt8) => Some(ScalarRepr::I8),
            Self::Int(IntWidth::Int16 | IntWidth::UInt16) => Some(ScalarRepr::I16),
            Self::Int(IntWidth::Int32 | IntWidth::UInt32) => Some(ScalarRepr::I32),
            Self::Int(IntWidth::Int128 | IntWidth::UInt128) => Some(ScalarRepr::I128),
            Self::Float32 => Some(ScalarRepr::F32),
            Self::Float64 => Some(ScalarRepr::F64),
            Self::Record(_) | Self::Choice(_) | Self::Array(..) | Self::Slice(_) | Self::StrSlice => None,
            _ => Some(ScalarRepr::I64),
        }
    }

    // @sace-calls scalar_repr
    /// In-memory storage class (`None` for aggregates): a `Bool` is one byte in memory but an
    /// `i64` value in registers; every other scalar is stored in its [`Self::scalar_repr`].
    #[must_use]
    pub fn mem_repr(&self) -> Option<ScalarRepr> {
        match self {
            Self::Bool => Some(ScalarRepr::I8),
            _ => self.scalar_repr(),
        }
    }

    /// `true` if two types share one storage layout (same aggregate, or same scalar class).
    #[must_use]
    pub fn same_layout(&self, other: &Self) -> bool {
        match (self.scalar_repr(), other.scalar_repr()) {
            (Some(a), Some(b)) => a == b,
            (None, None) => self == other,
            _ => false,
        }
    }
}

impl ScalarRepr {
    /// Byte width of one value of this storage class.
    #[must_use]
    pub const fn bytes(self) -> u32 {
        match self {
            Self::I8 => 1,
            Self::I16 => 2,
            Self::I32 | Self::F32 => 4,
            Self::I128 => 16,
            Self::I64 | Self::F64 => 8,
        }
    }
}

/// In-memory `(size, align)` of a non-aggregate value: views are three 8-byte words and every
/// other scalar takes its natural [`MirType::mem_repr`] width (C11 / Rust sizes: `Bool`,
/// `Int8`, `UInt8` one byte; `Int16`, `UInt16` two; `Int32`, `UInt32`, `Float32` four;
/// 64-bit numbers, `Decimal` and runtime handles one 8-byte slot).
pub(super) fn scalar_layout(ty: &MirType) -> (u32, u32) {
    match (ty, ty.mem_repr()) {
        (MirType::Slice(_) | MirType::StrSlice, _) => (VIEW_BYTES, 8),
        (_, Some(repr)) => (repr.bytes(), repr.bytes()),
        (_, None) => (8, 8),
    }
}

impl MirModule {
    #[must_use]
    pub fn function(&self, name: &str) -> Option<&MirFunction> {
        self.functions.iter().find(|f| f.name == name)
    }

    #[must_use]
    pub fn extern_fn(&self, name: &str) -> Option<&MirExtern> {
        self.externs.iter().find(|f| f.name == name)
    }

    /// In-memory byte size of a value of `ty` (arrays are `len` consecutive elements).
    // @sace-calls scalar_layout
    #[must_use]
    pub fn size_of(&self, ty: &MirType) -> u32 {
        match ty {
            MirType::Record(n) => self.records.get(n).map_or(8, |r| r.size),
            MirType::Choice(n) => self.choices.get(n).map_or(8, |c| c.size),
            MirType::Array(elem, len) => {
                self.size_of(elem).saturating_mul(u32::try_from(*len).unwrap_or(u32::MAX)).max(self.align_of(elem))
            }
            _ => scalar_layout(ty).0,
        }
    }

    /// In-memory byte alignment of a value of `ty` (a power of two).
    // @sace-calls scalar_layout
    #[must_use]
    pub fn align_of(&self, ty: &MirType) -> u32 {
        match ty {
            MirType::Record(n) => self.records.get(n).map_or(8, |r| r.align.max(1)),
            MirType::Choice(n) => self.choices.get(n).map_or(8, |c| c.align.max(1)),
            MirType::Array(elem, _) => self.align_of(elem),
            _ => scalar_layout(ty).1,
        }
    }

    // @sace-calls size_of
    /// Number of 64-bit words a value of `ty` occupies inside an `Own` box: its in-memory size
    /// rounded up to whole words, at least one (an `Int128` / `UInt128` takes two).
    #[must_use]
    pub fn word_count(&self, ty: &MirType) -> u32 {
        self.size_of(ty).div_ceil(8).max(1)
    }

    /// Record field lookup for `ty.field`.
    #[must_use]
    pub fn record_field(&self, ty: &MirType, field: &str) -> Option<&MirField> {
        let MirType::Record(name) = ty else {
            return None;
        };
        self.records.get(name)?.fields.iter().find(|f| f.name == field)
    }

    /// `true` if values of `ty` may hold `Decimal128` handles inline.
    // @sace-calls type_holds_decimal
    #[must_use]
    pub fn contains_decimal(&self, ty: &MirType) -> bool {
        type_holds_decimal(ty, &self.records, &self.choices)
    }

    /// `true` if values of `ty` own `Own` boxes inline (and so must be dropped or cloned).
    #[must_use]
    pub fn needs_drop(&self, ty: &MirType) -> bool {
        match ty {
            MirType::Own(_) => true,
            MirType::Array(elem, _) => self.needs_drop(elem),
            MirType::Record(n) => self.records.get(n).is_some_and(|r| r.fields.iter().any(|f| self.needs_drop(&f.ty))),
            MirType::Choice(n) => self.choices.get(n).is_some_and(|c| {
                c.variants.iter().any(|v| v.fields.iter().any(|f| self.needs_drop(&f.ty)))
            }),
            _ => false,
        }
    }

    /// `true` if values of `ty` hold a borrowed `Slice` / `StrSlice` view inline (an `Own`
    /// boundary is checked where that `Own` type itself is verified).
    #[must_use]
    pub fn holds_view(&self, ty: &MirType) -> bool {
        match ty {
            MirType::Slice(_) | MirType::StrSlice => true,
            MirType::Array(elem, _) => self.holds_view(elem),
            MirType::Record(n) => self.records.get(n).is_some_and(|r| r.fields.iter().any(|f| self.holds_view(&f.ty))),
            MirType::Choice(n) => self.choices.get(n).is_some_and(|c| {
                c.variants.iter().any(|v| v.fields.iter().any(|f| self.holds_view(&f.ty)))
            }),
            _ => false,
        }
    }
}

/// `true` if `ty` stores `Decimal128` handles directly (not inside opaque runtime handles).
fn type_holds_decimal(
    ty: &MirType,
    records: &BTreeMap<String, MirRecord>,
    choices: &BTreeMap<String, MirChoice>,
) -> bool {
    match ty {
        MirType::Decimal => true,
        MirType::Array(elem, _) => type_holds_decimal(elem, records, choices),
        MirType::Record(n) => records
            .get(n)
            .is_some_and(|r| r.fields.iter().any(|f| type_holds_decimal(&f.ty, records, choices))),
        MirType::Choice(n) => choices.get(n).is_some_and(|c| {
            c.variants
                .iter()
                .any(|v| v.fields.iter().any(|f| type_holds_decimal(&f.ty, records, choices)))
        }),
        _ => false,
    }
}
