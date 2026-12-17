//! [`WordsOpPlan`]: how one `MirExprKind::Runtime` container op over a
//! [`SlotStorage::InlineWords`] element (or map key / value) calls its [`words_symbol`] twin.
//!
//! Values travel through 8-aligned `words * 8`-byte buffers: a write zeroes its staging buffer
//! and packs the value canonically ([`PackPlan`]: record fields and array elements at their
//! `layout.rs` offsets, a choice's tag and only its *active* variant, `Bool` as 0 / 1, never a
//! padding or stale-lane byte), and passes a `ChildKind` table ([`ChildKindPlan`]) when the
//! slot `has_handles`. A read passes an out buffer and unpacks exactly `byte_size` bytes of it
//! ([`ReadPlan`]). Ops whose slots are all `Word64` get no plan: single-word code is unchanged.

use super::{abi_dense, abi_holds_child, abi_static_kinds};
use crate::mir::container_layout::{ChildKind, ContainerElemLayout, SlotStorage, elem_slot_layout, words_symbol};
use crate::mir::{MirModule, MirType, ScalarRepr};
use sal_core::builtins::{ContainerRole, lookup_builtin_by_rt};

/// The whole lowering of one words container op.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WordsOpPlan {
    /// The `*_words` runtime entrypoint to call.
    pub target: String,
    /// Constructor words passed before the source arguments (`new` / `new_bounded` only).
    pub new: Option<WordsNew>,
    /// One step per source argument, in order.
    pub args: Vec<WordsArg>,
    /// How the result comes back.
    pub ret: WordsRet,
}

/// Leading constant words of a `*_words` constructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WordsNew {
    /// Key slot words (maps only).
    pub key_words: Option<u32>,
    /// Element / value slot words.
    pub words: u32,
    /// Capacity sentinel (`-1`: unbounded `sal_rt_pool_new`).
    pub cap: Option<i64>,
}

impl WordsNew {
    /// The constructor words in call order.
    #[must_use]
    pub fn lead(&self) -> Vec<i64> {
        self.key_words.map(i64::from).into_iter().chain([i64::from(self.words)]).chain(self.cap).collect()
    }
}

/// How one source argument is passed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WordsArg {
    /// One scalar (handle, index, `Id`, capacity) widened to an `i64` word.
    Word,
    /// The value staged into a slot buffer passed by address; `pass_kinds`: its `ChildKind`
    /// table pointer follows (element / value writes of every family but `Set`).
    Stage { plan: StagePlan, pass_kinds: bool },
}

/// How a value is staged into a fresh slot buffer.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StagePlan {
    /// A `Word64` slot: the scalar widened to one `i64` word in an 8-byte buffer; null kinds.
    Word,
    /// `words` canonical words in a zeroed buffer, filled after the value is evaluated.
    Inline {
        words: u32,
        /// `Some` for an aggregate value (packed from its address); `None` stores the scalar.
        pack: Option<PackPlan>,
        kinds: ChildKindPlan,
    },
}

/// Canonical packing of the value at `src` into the zeroed image at `dst`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackPlan {
    /// Padding-free image: one copy of `bytes` bytes at alignment `align`.
    Memcpy { bytes: u32, align: u32 },
    /// Every record field at its offset, in declaration order.
    Fields(Vec<PackStep>),
    /// `len` elements `stride` bytes apart, packed by a counted loop.
    Array { len: usize, stride: u32, elem: Box<PackPlan> },
    /// The `tag`-wide tag, then only the active variant's fields (`(tag, fields)` of every
    /// variant that has fields); `ty` is the choice type.
    Choice { ty: MirType, tag: ScalarRepr, variants: Vec<(i64, Vec<PackStep>)> },
    /// `Unit`: nothing to write.
    Skip,
    /// A scalar leaf copied by load / store at its own type (`Bool` canonicalized to 0 / 1).
    Scalar(MirType),
}

/// One field packed at byte `offset` of both images.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackStep {
    pub offset: u32,
    pub plan: PackPlan,
}

/// The `ChildKind` table operand of a write.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChildKindPlan {
    /// The slot holds no handles: a null pointer.
    None,
    /// No choice decides it: one constant byte per word.
    Static(Vec<u8>),
    /// A zeroed `words`-byte stack table filled by an active-variant walk of the staged image.
    Walk(KindWalk),
}

/// Runtime walk storing the `ChildKind` byte of every child handle (word `w` of the slot).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum KindWalk {
    /// A child handle of this (non-`Plain`) kind byte at the current word.
    Leaf(u8),
    /// The record fields that hold children (word `w + offset / 8`).
    Fields(Vec<KindStep>),
    /// `len` elements `stride` bytes apart (word `w + i * stride / 8`), walked by a loop.
    Array { len: usize, stride: u32, elem: Box<KindWalk> },
    /// Branch on the loaded tag of choice `ty`: `(tag, fields holding children)` per variant.
    Choice { ty: MirType, variants: Vec<(i64, Vec<KindStep>)> },
    /// Nothing to store.
    Skip,
}

/// One field walked at byte `offset` (word `offset / 8` past the parent).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KindStep {
    pub offset: u32,
    pub walk: KindWalk,
}

/// How the op returns its result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WordsRet {
    /// One `i64` word narrowed to the result type.
    Word,
    /// An out buffer appended to the arguments, then unpacked.
    Read(ReadPlan),
}

/// Out buffer of a reader op.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReadPlan {
    /// Slot words; the buffer is `words * 8` bytes, 8-aligned.
    pub words: u32,
    /// Natural size / alignment of the value: exactly these bytes are copied out.
    pub byte_size: u32,
    pub byte_align: u32,
    pub unpack: Unpack,
}

/// How a read result leaves the out buffer.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Unpack {
    /// An aggregate copied into the destination; `in_place`: a whole-word, 8-aligned slot whose
    /// destination is passed as the out buffer itself (the runtime leaves it untouched on a trap).
    Aggregate { in_place: bool },
    /// An inline scalar loaded at its own type.
    Scalar,
    /// A `Word64` slot: one `i64` word narrowed to the result type.
    Word,
}

/// Key and value slot layouts of a words container (`key == val` for one-type families).
#[derive(Debug, Clone, Copy)]
struct WordsSlots {
    key: ContainerElemLayout,
    val: ContainerElemLayout,
}

/// The slots of the `family` container an op works on (`first` argument, else result `ret`),
/// if any of them is [`SlotStorage::InlineWords`]; `None` keeps the single-word path.
fn words_slots(mir: &MirModule, first: Option<&MirType>, ret: &MirType, family: &str) -> Option<WordsSlots> {
    let of = |t: &MirType| match t {
        MirType::Container(f, targs) if f.eq_ignore_ascii_case(family) => Some(targs.clone()),
        _ => None,
    };
    let targs = first.and_then(of).or_else(|| of(ret))?;
    let slots = match (family, targs.as_slice()) {
        ("map", [k, v]) => WordsSlots { key: elem_slot_layout(mir, k).ok()?, val: elem_slot_layout(mir, v).ok()? },
        ("list" | "set" | "queue" | "pool", [t]) => {
            let layout = elem_slot_layout(mir, t).ok()?;
            WordsSlots { key: layout, val: layout }
        }
        _ => return None,
    };
    let words = |l: &ContainerElemLayout| matches!(l.storage, SlotStorage::InlineWords { .. });
    (words(&slots.key) || words(&slots.val)).then_some(slots)
}

// @sace-calls words_slots
// @sace-calls words_symbol
// @sace-calls words_stage_plan
// @sace-calls words_read_plan
// @sace-calls lookup_builtin_by_rt
/// The plan of runtime op `symbol` with argument types `arg_tys` and result type `ret_ty`, or
/// `None` when it is not a container op over an [`SlotStorage::InlineWords`] slot.
#[must_use]
pub fn words_op_plan(mir: &MirModule, symbol: &str, arg_tys: &[&MirType], ret_ty: &MirType) -> Option<WordsOpPlan> {
    let (family, verb) = symbol.strip_prefix("sal_rt_")?.split_once('_')?;
    let slots = words_slots(mir, arg_tys.first().copied(), ret_ty, family)?;
    let target = words_symbol(symbol)?;
    // Element (`E`, map value) and key (`K`) roles are staged / read through slot buffers; every
    // other role (container, index, `Id`, `Bool`) is one word.
    let op = lookup_builtin_by_rt(symbol).and_then(|spec| spec.container);
    let roles = op.map_or(&[][..], |op| op.params);
    let new = matches!(verb, "new" | "new_bounded").then(|| WordsNew {
        key_words: (family == "map").then(|| slots.key.slot_words()),
        words: slots.val.slot_words(),
        cap: (symbol == "sal_rt_pool_new").then_some(-1),
    });
    let args = arg_tys.iter().enumerate().map(|(idx, ty)| match roles.get(idx) {
        Some(ContainerRole::E) => WordsArg::Stage { plan: words_stage_plan(mir, ty, slots.val), pass_kinds: family != "set" },
        Some(ContainerRole::K) => WordsArg::Stage { plan: words_stage_plan(mir, ty, slots.key), pass_kinds: false },
        _ => WordsArg::Word,
    });
    let ret = match op.map(|op| op.ret) {
        Some(ContainerRole::E) => WordsRet::Read(words_read_plan(ret_ty, slots.val)),
        Some(ContainerRole::K) => WordsRet::Read(words_read_plan(ret_ty, slots.key)),
        _ => WordsRet::Word,
    };
    Some(WordsOpPlan { target, new, args: args.collect(), ret })
}

/// The out buffer and unpacking of a `ret`-typed read of a `layout` slot.
fn words_read_plan(ret: &MirType, layout: ContainerElemLayout) -> ReadPlan {
    let words = layout.slot_words();
    let inline = matches!(layout.storage, SlotStorage::InlineWords { .. });
    let unpack = if ret.is_aggregate() {
        Unpack::Aggregate { in_place: inline && layout.byte_size == words.saturating_mul(8) && layout.byte_align == 8 }
    } else if inline {
        Unpack::Scalar
    } else {
        Unpack::Word
    };
    ReadPlan { words, byte_size: layout.byte_size, byte_align: layout.byte_align, unpack }
}

// @sace-calls words_pack_plan
// @sace-calls words_kind_plan
/// How a `ty` value is staged into a `layout` slot buffer.
fn words_stage_plan(mir: &MirModule, ty: &MirType, layout: ContainerElemLayout) -> StagePlan {
    let SlotStorage::InlineWords { words, has_handles } = layout.storage else { return StagePlan::Word };
    let pack = ty.is_aggregate().then(|| words_pack_plan(mir, ty));
    let kinds = if has_handles { words_kind_plan(mir, ty, words) } else { ChildKindPlan::None };
    StagePlan::Inline { words, pack, kinds }
}

// @sace-calls abi_dense
// @sace-calls words_pack_fields
/// Canonical packing of a `ty` value: dense parts by one copy, records field by field, arrays
/// element by element, choices by active variant, scalars by load / store, `Unit` left zero.
#[must_use]
pub fn words_pack_plan(mir: &MirModule, ty: &MirType) -> PackPlan {
    if ty.is_aggregate() && abi_dense(mir, ty) {
        return PackPlan::Memcpy { bytes: mir.size_of(ty), align: mir.align_of(ty) };
    }
    match ty {
        MirType::Record(n) => PackPlan::Fields(words_pack_fields(mir, mir.records.get(n).map_or(&[][..], |r| &r.fields))),
        MirType::Array(elem, len) => PackPlan::Array { len: *len, stride: mir.size_of(elem), elem: Box::new(words_pack_plan(mir, elem)) },
        MirType::Choice(n) => mir.choices.get(n).map_or(PackPlan::Skip, |c| PackPlan::Choice {
            ty: ty.clone(),
            tag: c.tag_repr(),
            variants: c.variants.iter().filter(|v| !v.fields.is_empty()).map(|v| (v.tag, words_pack_fields(mir, &v.fields))).collect(),
        }),
        MirType::Unit => PackPlan::Skip,
        _ => PackPlan::Scalar(ty.clone()),
    }
}

// @sace-calls words_pack_plan
/// One [`PackStep`] per field.
fn words_pack_fields(mir: &MirModule, fields: &[crate::mir::MirField]) -> Vec<PackStep> {
    fields.iter().map(|f| PackStep { offset: f.offset, plan: words_pack_plan(mir, &f.ty) }).collect()
}

// @sace-calls abi_static_kinds
// @sace-calls words_kind_walk
/// The `ChildKind` table of a `words`-word `ty` value whose slot has handles.
#[must_use]
pub fn words_kind_plan(mir: &MirModule, ty: &MirType, words: u32) -> ChildKindPlan {
    let mut bytes = vec![0_u8; usize::try_from(words).unwrap_or(0)];
    if abi_static_kinds(mir, ty, 0, &mut bytes) {
        return ChildKindPlan::Static(bytes);
    }
    ChildKindPlan::Walk(words_kind_walk(mir, ty))
}

// @sace-calls abi_holds_child
// @sace-calls words_kind_fields
/// The runtime `ChildKind` walk of a `ty` value: records, arrays, and only a choice's active variant.
fn words_kind_walk(mir: &MirModule, ty: &MirType) -> KindWalk {
    match ty {
        MirType::Container(..) | MirType::String if ChildKind::of(ty) != ChildKind::Plain => KindWalk::Leaf(ChildKind::of(ty) as u8),
        MirType::Record(n) => KindWalk::Fields(words_kind_fields(mir, mir.records.get(n).map_or(&[][..], |r| &r.fields))),
        MirType::Array(elem, len) if abi_holds_child(mir, elem) => {
            KindWalk::Array { len: *len, stride: mir.size_of(elem), elem: Box::new(words_kind_walk(mir, elem)) }
        }
        MirType::Choice(n) => {
            let variants = mir.choices.get(n).into_iter().flat_map(|c| &c.variants);
            let owning: Vec<_> = variants.filter(|v| v.fields.iter().any(|f| abi_holds_child(mir, &f.ty))).map(|v| (v.tag, words_kind_fields(mir, &v.fields))).collect();
            if owning.is_empty() { KindWalk::Skip } else { KindWalk::Choice { ty: ty.clone(), variants: owning } }
        }
        _ => KindWalk::Skip,
    }
}

// @sace-calls abi_holds_child
// @sace-calls words_kind_walk
/// One [`KindStep`] per field that holds a child.
fn words_kind_fields(mir: &MirModule, fields: &[crate::mir::MirField]) -> Vec<KindStep> {
    fields.iter().filter(|f| abi_holds_child(mir, &f.ty)).map(|f| KindStep { offset: f.offset, walk: words_kind_walk(mir, &f.ty) }).collect()
}
