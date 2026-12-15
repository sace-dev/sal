//! Container slot rules shared by the checker (`checker::wellformed`) and `SAL-MIR`
//! (`container_layout::elem_slot_layout`, `poly::alias_value`, `own_pass::release`): the slot
//! size and nesting limits, and [`SlotLeaf`], the exhaustive allowlist of what a leaf type may
//! be inside a container slot. Every built-in type names its leaf in
//! [`super::types::BUILTIN_TYPES`]; a type nobody lists is not storable (fail closed).

use super::ContainerFamily;

/// Largest multi-word element, in words (32 KiB). Every backend stages a slot through stack
/// buffers next to the value itself, so a larger element is rejected up front instead of
/// overflowing a thread stack at run time.
pub const MAX_SLOT_WORDS: u32 = 4096;

/// Most `Array` elements holding container handles that a borrowed container read aliases, and
/// that a scope exit releases one by one: larger arrays of handles are rejected, never leaked.
pub const MAX_ALIAS_ELEMS: usize = 256;

/// Deepest record / choice / array / unit nesting walked to classify a slot.
pub const MAX_SLOT_DEPTH: usize = 64;

/// Why a `Decimal` cannot sit in a container slot.
pub const DECIMAL_REASON: &str = "`Decimal` handles are frame-scoped and would dangle inside a container";

/// Why an `Own` box cannot sit in a container slot.
pub const OWN_REASON: &str = "`Own` boxes inside a container would escape scope-based drops";

/// Why a borrowed view cannot sit in a container slot.
pub const VIEW_REASON: &str = "borrowed `Slice` / `StrSlice` views cannot outlive their source inside a container";

/// What one leaf type is inside a container slot. Matching on it is exhaustive by design: a new
/// leaf kind must decide whether it is storable and key-comparable everywhere at once.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotLeaf {
    /// An integer or `Bool`: canonical words, key-comparable.
    KeyWord,
    /// A float, `String`, `Unit` or function value: stored, never a key.
    Value,
    /// A `List` / `Map` / `Set` / `Queue` handle the slot owns as a child (one reference).
    CowChild,
    /// An `Id<T>` pool index: stored by value, never a key.
    PoolId,
    /// A `Pool`, `Bytes` buffer or opaque handle: no runtime clone or child kind, never stored.
    Opaque,
    /// A frame-scoped `Decimal` handle, never stored.
    Decimal,
    /// An `Own` box, never stored.
    Own,
    /// A borrowed `Slice` / `StrSlice` view, never stored.
    View,
    /// A record, choice, array, `Option`, `Result` or `Secret`: classified by its parts.
    Aggregate,
}

impl SlotLeaf {
    /// `Some(Ok(key-comparable))` for a storable leaf, `Some(Err(reason))` for one no slot may
    /// hold (`what` names it), `None` for an aggregate whose parts decide.
    #[must_use]
    pub fn verdict(self, what: &str) -> Option<Result<bool, String>> {
        match self {
            Self::KeyWord => Some(Ok(true)),
            Self::Value | Self::CowChild | Self::PoolId => Some(Ok(false)),
            Self::Opaque => Some(Err(opaque_reason(what))),
            Self::Decimal => Some(Err(DECIMAL_REASON.to_string())),
            Self::Own => Some(Err(OWN_REASON.to_string())),
            Self::View => Some(Err(VIEW_REASON.to_string())),
            Self::Aggregate => None,
        }
    }
}

/// Why a `what` handle without a runtime clone or child kind cannot be stored.
#[must_use]
pub fn opaque_reason(what: &str) -> String {
    format!("a `{what}` handle has no runtime clone or child kind, so a stored copy could not own it (store an `Id` or index instead)")
}

/// Why a slot of `what` taking `words` words is over [`MAX_SLOT_WORDS`].
#[must_use]
pub fn oversized_reason(what: &str, words: u64) -> String {
    format!("{what} is {words} words, over the {MAX_SLOT_WORDS}-word container slot limit")
}

/// Whether type argument `index` of `family` is a raw-word key (`Map` key, `Set` element) rather
/// than a stored value (an `Id<T>` checks `T` like its pool); `None` for an out-of-range argument.
#[must_use]
pub const fn slot_is_key(family: ContainerFamily, index: usize) -> Option<bool> {
    match (family, index) {
        (ContainerFamily::List | ContainerFamily::Queue | ContainerFamily::Pool | ContainerFamily::Id, 0) | (ContainerFamily::Map, 1) => Some(false),
        (ContainerFamily::Map | ContainerFamily::Set, 0) => Some(true),
        _ => None,
    }
}
