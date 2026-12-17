//! `SAL-7` (SAL 1.1.4) container slot contract (ABI: `docs/design/SAL_1_1_4_CONTAINERS.md`).
//!
//! [`SlotStorage::Word64`] is the existing one-word ABI, unchanged. [`SlotStorage::InlineWords`]
//! values take `ceil(size_of(T) / 8)` little-endian words of their `layout.rs` bytes, packed
//! canonically (zeroed buffer; a choice writes only its tag and active variant); with `has_handles`
//! the runtime owns one reference per stored [`ChildKind`] child. A bare child `List` / `Map` /
//! `Set` / `Queue` / `String` element is a one-word `InlineWords` slot with a handle, so
//! `List<List<T>>` and `List<String>` retain and release their children exactly like `List<Row>`
//! (a `String` field of a record element is a [`ChildKind::Str`] word too). Keys compare canonical words:
//! `Int8`..`UInt64` / `Bool`, and multi-word values whose every leaf is an integer or `Bool`.

use super::{MirModule, MirType, checked_type_size};
use sal_core::builtins::slot_rules::{MAX_SLOT_DEPTH, MAX_SLOT_WORDS, SlotLeaf, oversized_reason};
use sal_core::builtins::{ContainerFamily, types};
use sal_core::numeric::IntWidth;

/// Storage class of one container slot.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlotStorage {
    /// One `i64` word through the existing single-word `sal_rt_*` entrypoints.
    Word64,
    /// `words` canonical words via `sal_rt_*_words`; `has_handles`: writes pass [`ChildKind`]s.
    InlineWords { words: u32, has_handles: bool },
}

/// Slot contract of one container element, key or value type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContainerElemLayout {
    pub storage: SlotStorage,
    /// Natural size of one value (`MirModule::size_of`); a slot is `slot_words() * 8` bytes.
    pub byte_size: u32,
    /// Natural alignment of one value (`MirModule::align_of`).
    pub byte_align: u32,
    /// `true` if the canonical words may be a `Map` key / `Set` element.
    pub can_be_map_key: bool,
}

impl ContainerElemLayout {
    /// 64-bit words one slot occupies (`1` for [`SlotStorage::Word64`]).
    #[must_use]
    pub const fn slot_words(&self) -> u32 {
        if let SlotStorage::InlineWords { words, .. } = self.storage { words } else { 1 }
    }
}

/// Per-word child-handle kind (`as u8` is the ABI byte) in the `kinds` array of the `*_words`
/// write entrypoints (`Plain` also marks words of an inactive choice variant). A `Str` word owns
/// its own `String` handle: a write stores a [`STR_CLONE_SYMBOL`] copy (an interned literal is
/// shared, it is immortal) and an overwrite, removal or final drop releases it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ChildKind { Plain = 0, List = 1, Map = 2, Set = 3, Queue = 4, Str = 5 }

/// `(h) -> h'`: an independently owned `String` handle equal to `h` (a fresh copy; an interned
/// literal or null `h` is returned as is). Like a `CoW` clone it never shares a releasable handle,
/// so the scope-exit release of one owner can never free another owner's string.
pub const STR_CLONE_SYMBOL: &str = "sal_rt_str_clone";

impl ChildKind {
    /// Kind of a word holding a value of `ty`: an owned `CoW` container or `String` handle, else
    /// `Plain`.
    #[must_use]
    pub fn of(ty: &MirType) -> Self {
        if *ty == MirType::String {
            return Self::Str;
        }
        let MirType::Container(family, _) = ty else { return Self::Plain };
        match ContainerFamily::from_name(family) {
            Some(ContainerFamily::List) => Self::List,
            Some(ContainerFamily::Map) => Self::Map,
            Some(ContainerFamily::Set) => Self::Set,
            Some(ContainerFamily::Queue) => Self::Queue,
            Some(ContainerFamily::Pool | ContainerFamily::Id) | None => Self::Plain,
        }
    }
}

/// `SAL-7` entrypoint replacing container op `symbol` for a [`SlotStorage::InlineWords`] slot.
///
/// `clone` / `drop` / `rc` / `len` become the shared `sal_rt_words_*` lifecycle ops, `poolNew`
/// `sal_rt_pool_new_words` (capacity `-1`: the default), `poolNewBounded` the trapping-on-negative
/// `sal_rt_pool_new_bounded_words`, every other op `{symbol}_words`; `None` otherwise.
#[must_use]
pub fn words_symbol(symbol: &str) -> Option<String> {
    let (prefix, verb) = symbol.strip_prefix("sal_rt_")?.split_once('_')?;
    let family = ContainerFamily::ALL
        .into_iter()
        .find(|f| f.rt_prefix() == prefix && types::has_flag(f.name(), types::MUTABLE))?;
    match (family, verb) {
        (_, "clone" | "drop" | "rc" | "len") => Some(format!("sal_rt_words_{verb}")),
        (ContainerFamily::Pool, "new") => Some("sal_rt_pool_new_words".to_string()),
        _ => Some(format!("{symbol}_words")),
    }
}

/// The [`SlotLeaf`] of a `ty` value: an exhaustive match over every [`MirType`] (a container
/// family takes its `BUILTIN_TYPES` leaf; an unknown one is opaque).
fn mir_leaf(ty: &MirType) -> SlotLeaf {
    match ty {
        MirType::Int(_) | MirType::Bool => SlotLeaf::KeyWord,
        MirType::Float32 | MirType::Float64 | MirType::String | MirType::Unit => SlotLeaf::Value,
        MirType::Decimal => SlotLeaf::Decimal,
        MirType::Own(_) => SlotLeaf::Own,
        MirType::Slice(_) | MirType::StrSlice => SlotLeaf::View,
        MirType::Bytes | MirType::Handle => SlotLeaf::Opaque,
        MirType::Container(family, _) => types::slot_leaf(family).unwrap_or(SlotLeaf::Opaque),
        MirType::Record(_) | MirType::Choice(_) | MirType::Array(..) => SlotLeaf::Aggregate,
    }
}

/// The name a rejected leaf is reported by.
fn leaf_name(ty: &MirType) -> String {
    match ty {
        MirType::Container(family, _) => family.clone(),
        _ => format!("{ty:?}"),
    }
}

// @sace-calls mir_leaf
// @sace-calls leaf_name
// @sace-calls fold_leaves
/// Leaves of a multi-word value: `(holds an owned child handle, every leaf is key-comparable)`.
fn leaves(mir: &MirModule, ty: &MirType, depth: usize) -> Result<(bool, bool), String> {
    if depth > MAX_SLOT_DEPTH {
        return Err(format!("{ty:?} nests too deeply to lay out as container words"));
    }
    let leaf = mir_leaf(ty);
    if let Some(verdict) = leaf.verdict(&leaf_name(ty)) {
        let owned = leaf == SlotLeaf::CowChild || *ty == MirType::String;
        return verdict.map(|key| (owned, key && !owned));
    }
    match ty {
        MirType::Array(elem, _) => leaves(mir, elem, depth + 1),
        MirType::Record(n) => {
            let rec = mir.records.get(n).ok_or_else(|| format!("unknown record `{n}`"))?;
            fold_leaves(mir, rec.fields.iter().map(|f| &f.ty), depth)
        }
        MirType::Choice(n) => {
            let choice = mir.choices.get(n).ok_or_else(|| format!("unknown choice `{n}`"))?;
            fold_leaves(mir, choice.variants.iter().flat_map(|v| &v.fields).map(|f| &f.ty), depth)
        }
        _ => Err(format!("{ty:?} cannot be laid out as container words")),
    }
}

// @sace-calls leaves
/// [`leaves`] of every type in `tys`, combined (`(false, true)` for none).
fn fold_leaves<'t>(mir: &MirModule, mut tys: impl Iterator<Item = &'t MirType>, depth: usize) -> Result<(bool, bool), String> {
    tys.try_fold((false, true), |(h, k), ty| leaves(mir, ty, depth + 1).map(|(h2, k2)| (h || h2, k && k2)))
}

// @sace-calls checked_type_size
// @sace-calls leaves
/// Slot contract of a container element, key or value of type `ty` (see the module docs).
///
/// # Errors
/// Returns why `ty` cannot be stored in a native container slot.
pub fn elem_slot_layout(mir: &MirModule, ty: &MirType) -> Result<ContainerElemLayout, String> {
    let word = |key| Ok(ContainerElemLayout { storage: SlotStorage::Word64, byte_size: mir.size_of(ty), byte_align: mir.align_of(ty), can_be_map_key: key });
    match (ty, mir_leaf(ty)) {
        (MirType::Int(w), _) if !matches!(w, IntWidth::Int128 | IntWidth::UInt128) => word(true),
        (MirType::Bool, _) => word(true),
        // A `String` word owns its handle ([`ChildKind::Str`]), like a bare child container.
        (MirType::String, _) | (_, SlotLeaf::CowChild) => {
            let storage = SlotStorage::InlineWords { words: 1, has_handles: true };
            Ok(ContainerElemLayout { storage, byte_size: 8, byte_align: 8, can_be_map_key: false })
        }
        // A bare opaque handle (a function value) is one plain word; `Pool` / `Bytes` never are.
        (_, SlotLeaf::Value | SlotLeaf::PoolId) | (MirType::Handle, _) => word(false),
        (_, SlotLeaf::KeyWord | SlotLeaf::Aggregate) => {
            let byte_size = checked_type_size(mir, ty, "container element").map_err(|e| e.to_string())?;
            let (has_handles, can_be_map_key) = leaves(mir, ty, 0)?;
            let words = byte_size.div_ceil(8);
            if words > MAX_SLOT_WORDS {
                return Err(oversized_reason(&format!("{ty:?}"), u64::from(words)));
            }
            let storage = SlotStorage::InlineWords { words, has_handles };
            Ok(ContainerElemLayout { storage, byte_size, byte_align: mir.align_of(ty), can_be_map_key })
        }
        (_, leaf @ (SlotLeaf::Opaque | SlotLeaf::Decimal | SlotLeaf::Own | SlotLeaf::View)) => {
            Err(leaf.verdict(&leaf_name(ty)).and_then(Result::err).unwrap_or_default())
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ChildKind, ContainerElemLayout, SlotStorage, elem_slot_layout, words_symbol};
    use crate::mir::{MirModule, MirType, lower_module_to_mir};
    use sal_core::numeric::IntWidth::{Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128};
    use sal_core::parse_module;

    const SRC: &str = "record Pt\n  x: Int\n  y: Int32\nend\nrecord Flags\n  a: Bool\n  b: Bool\nend\n\
        record Named\n  id: Int\n  name: String\nend\nrecord Holder\n  xs: List<Int>\n  n: Int\nend\n\
        record Fl\n  f: Float64\n  n: Int\nend\nrecord Dec\n  d: Decimal\nend\nrecord Boxed\n  b: Own<Int>\nend\n\
        choice Shape\n  Dot\n  Circle(r: Int)\n  Pair(a: Int128, b: Int)\nend\n\
        choice Bag\n  NoItems\n  Items(xs: List<Int>)\nend\nfunction f() returns Int do return 0 end\n";

    // @sace-calls lower_module_to_mir
    fn module() -> Result<MirModule, String> {
        lower_module_to_mir(&parse_module(SRC).map_err(|e| e.to_string())?, None).map_err(|e| e.to_string())
    }

    fn ty(name: &str, args: Vec<MirType>) -> MirType {
        match name {
            "Pt" | "Flags" | "Named" | "Holder" | "Fl" | "Dec" | "Boxed" | "NoRec" => MirType::Record(name.to_string()),
            "Shape" | "Bag" | "NoChoice" => MirType::Choice(name.to_string()),
            _ => MirType::Container(name.to_string(), args),
        }
    }

    // @sace-calls elem_slot_layout
    // @sace-calls slot_words
    // @sace-calls words_symbol
    // @sace-calls of
    // @sace-calls ty
    /// Single-word types keep the unchanged `Word64` ABI; only narrow ints and `Bool` are keys.
    #[test]
    fn single_word_types_keep_the_word64_abi() -> Result<(), String> {
        let mir = MirModule::default();
        let word = |n, key| ContainerElemLayout { storage: SlotStorage::Word64, byte_size: n, byte_align: n, can_be_map_key: key };
        for (w, n) in [(Int8, 1), (UInt8, 1), (Int16, 2), (UInt16, 2), (Int32, 4), (UInt32, 4), (Int64, 8), (UInt64, 8)] {
            assert_eq!(elem_slot_layout(&mir, &MirType::Int(w))?, word(n, true), "{w:?}");
        }
        assert_eq!((elem_slot_layout(&mir, &MirType::Bool)?, elem_slot_layout(&mir, &MirType::Float32)?), (word(1, true), word(4, false)));
        let list = ty("List", vec![MirType::Int(Int64)]);
        for t in [MirType::Float64, MirType::Handle, MirType::Unit, ty("Id", vec![])] {
            let layout = elem_slot_layout(&mir, &t)?;
            assert_eq!((layout, layout.slot_words()), (word(8, false), 1), "{t:?}");
        }
        let child = ContainerElemLayout { storage: SlotStorage::InlineWords { words: 1, has_handles: true }, byte_size: 8, byte_align: 8, can_be_map_key: false };
        for t in [list.clone(), ty("Map", vec![]), ty("Set", vec![]), ty("Queue", vec![]), MirType::String] {
            assert_eq!(elem_slot_layout(&mir, &t)?, child, "a bare child container or `String` owns its handle: {t:?}");
        }
        let kinds = [list, ty("Map", vec![]), ty("Set", vec![]), ty("Queue", vec![]), MirType::String, ty("Pool", vec![]), MirType::Bytes];
        assert_eq!(kinds.iter().map(|t| ChildKind::of(t) as u8).collect::<Vec<_>>(), [1, 2, 3, 4, 5, 0, 0]);
        let syms = ["sal_rt_list_push", "sal_rt_map_val_at", "sal_rt_queue_len", "sal_rt_pool_new_bounded", "sal_rt_pool_new", "sal_rt_set_drop", "sal_rt_str_eq"];
        let want = [Some("sal_rt_list_push_words"), Some("sal_rt_map_val_at_words"), Some("sal_rt_words_len"), Some("sal_rt_pool_new_bounded_words"), Some("sal_rt_pool_new_words"), Some("sal_rt_words_drop"), None];
        assert_eq!(syms.map(words_symbol), want.map(|w| w.map(str::to_string)));
        Ok(())
    }

    // @sace-calls module
    // @sace-calls elem_slot_layout
    // @sace-calls slot_words
    // @sace-calls ty
    /// Multi-word values take exactly `ceil(size_of / 8)` layout words; keys are int / bool-only.
    #[test]
    fn multi_word_values_take_exact_layout_words() -> Result<(), String> {
        let mir = module()?;
        let arr = |t: MirType, n: usize| MirType::Array(Box::new(t), n);
        let cases = [
            (MirType::Int(Int128), 2, false, 16, 16, true), (MirType::Int(UInt128), 2, false, 16, 16, true),
            (ty("Pt", vec![]), 2, false, 16, 8, true), (ty("Flags", vec![]), 1, false, 2, 1, true),
            (ty("Named", vec![]), 2, true, 16, 8, false), (ty("Holder", vec![]), 2, true, 16, 8, false),
            (ty("Fl", vec![]), 2, false, 16, 8, false), (ty("Shape", vec![]), 6, false, 48, 16, true),
            (ty("Bag", vec![]), 2, true, 16, 8, false), (arr(MirType::Int(Int64), 4), 4, false, 32, 8, true),
            (arr(MirType::Float64, 3), 3, false, 24, 8, false), (arr(ty("Holder", vec![]), 2), 4, true, 32, 8, false),
        ];
        for (t, words, has_handles, byte_size, byte_align, key) in cases {
            let want = ContainerElemLayout { storage: SlotStorage::InlineWords { words, has_handles }, byte_size, byte_align, can_be_map_key: key };
            let got = elem_slot_layout(&mir, &t)?;
            assert_eq!((got, got.slot_words()), (want, words), "{t:?}");
        }
        Ok(())
    }

    // @sace-calls module
    // @sace-calls elem_slot_layout
    // @sace-calls ty
    /// Unsupported elements fail closed with a reason naming the offending part.
    #[test]
    fn unsupported_elements_fail_closed_with_reasons() -> Result<(), String> {
        let mir = module()?;
        let arr = |t: MirType, n: usize| MirType::Array(Box::new(t), n);
        let i64t = MirType::Int(Int64);
        let cases = [
            (MirType::Decimal, "Decimal"), (MirType::Own(Box::new(i64t.clone())), "Own"),
            (MirType::Slice(Box::new(i64t.clone())), "views"), (MirType::StrSlice, "views"),
            (ty("Dec", vec![]), "Decimal"), (ty("Boxed", vec![]), "Own"), (arr(MirType::StrSlice, 1), "views"),
            (arr(MirType::Bytes, 2), "Bytes"), (arr(ty("Pool", vec![i64t.clone()]), 1), "Pool"),
            (arr(MirType::Handle, 2), "`Handle`"), (ty("NoRec", vec![]), "unknown record"), (MirType::Bytes, "`Bytes`"),
            (ty("Pool", vec![i64t.clone()]), "`Pool`"),
            (ty("NoChoice", vec![]), "unknown choice"), (arr(i64t.clone(), 4097), "slot limit"), (arr(i64t.clone(), 1 << 21), "slot limit"),
            (arr(i64t, 1 << 22), "layout"),
        ];
        for (t, needle) in cases {
            let err = elem_slot_layout(&mir, &t).err().ok_or_else(|| format!("{t:?} must be rejected"))?;
            assert!(err.contains(needle), "{t:?}: {err}");
        }
        Ok(())
    }
}
