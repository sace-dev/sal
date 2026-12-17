//! Naturally aligned aggregate layout for `SAL-MIR`: the single layout authority.
//!
//! Every type has an in-memory `(size, align)`: scalars take their natural [`MirType::mem_repr`]
//! width (1 / 2 / 4 / 8 bytes), handles one 8-byte slot, `Slice` / `StrSlice` views three slots, and nested
//! aggregates are stored inline. Records lay their fields out in declaration order, each at the
//! next offset aligned to its own alignment; a record is aligned to its most-aligned field and
//! its size is rounded up to that alignment (never zero). Choices put an unsigned
//! [`MirChoice::tag_bytes`]-wide tag at offset 0 and every variant's payload at one shared offset
//! aligned for the most-aligned payload field. Fixed `Array<T, N>` values are `N` consecutive
//! elements (stride `size_of(T)`), so arrays nest inside records, choices and other arrays.
//! Choice variant tags are numbered here in declaration order, and value cycles (including
//! through arrays) and aggregates larger than [`MAX_AGG_BYTES`] are rejected.

use super::ty::scalar_layout;
use super::{MirChoice, MirError, MirModule, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Largest aggregate the native backends lay out (matches the Cranelift limit).
const MAX_AGG_BYTES: u32 = 16 * 1024 * 1024;

/// Smallest alignment (and so size) of a record or choice: an empty record takes one byte.
const MIN_AGG_ALIGN: u32 = 1;

/// Aggregate identity: `(is_choice, name)`.
type AggKey = (bool, String);

/// In-memory `(size, align)` of one value.
type Layout = (u32, u32);

/// Variant name -> `(owning choice, tag index)`, as numbered by [`layout_module`].
pub(crate) type VariantIndex = BTreeMap<String, (String, usize)>;

/// Field offsets of one aggregate (one list for a record, one per choice variant) and its layout.
struct AggPlan {
    offsets: Vec<Vec<u32>>,
    size: u32,
    align: u32,
}

struct Sizer<'m> {
    module: &'m MirModule,
    layouts: BTreeMap<AggKey, Layout>,
    visiting: BTreeSet<AggKey>,
}

fn too_big(owner: &str) -> MirError {
    MirError::Layout(format!("aggregate `{owner}` exceeds maximum layout size ({MAX_AGG_BYTES} bytes)"))
}

/// Byte width of the unsigned tag of a choice with `variants` variants: `u8` up to 256
/// variants, `u16` up to 65 536, else `u32`.
const fn choice_tag_bytes(variants: usize) -> u32 {
    if variants <= 1 << 8 {
        1
    } else if variants <= 1 << 16 {
        2
    } else {
        4
    }
}

// @sace-calls too_big
/// `cursor` rounded up to a multiple of `align` (a power of two), bounded by [`MAX_AGG_BYTES`].
fn align_up(cursor: u32, align: u32, owner: &str) -> Result<u32, MirError> {
    let mask = align.saturating_sub(1);
    let up = cursor.checked_add(mask).ok_or_else(|| too_big(owner))? & !mask;
    if up > MAX_AGG_BYTES {
        return Err(too_big(owner));
    }
    Ok(up)
}

impl Sizer<'_> {
    // @sace-calls aggregate
    // @sace-calls scalar_layout
    // @sace-calls too_big
    /// In-memory `(size, align)` of one value of `ty`.
    fn layout(&mut self, ty: &MirType, owner: &str) -> Result<Layout, MirError> {
        match ty {
            MirType::Record(n) => self.aggregate((false, n.clone())),
            MirType::Choice(n) => self.aggregate((true, n.clone())),
            MirType::Array(elem, len) => {
                let (size, align) = self.layout(elem, owner)?;
                let len = u32::try_from(*len).map_err(|_| too_big(owner))?;
                let total = size.checked_mul(len).filter(|t| *t <= MAX_AGG_BYTES).ok_or_else(|| too_big(owner))?;
                Ok((total.max(align), align))
            }
            _ => Ok(scalar_layout(ty)),
        }
    }

    // @sace-calls layout
    // @sace-calls align_up
    // @sace-calls too_big
    /// Lay `tys` out from `start`, each at its own alignment: every offset, the end offset, and
    /// the largest alignment (`1` without fields).
    fn place_fields<'t>(
        &mut self,
        tys: impl IntoIterator<Item = &'t MirType>,
        start: u32,
        owner: &str,
    ) -> Result<(Vec<u32>, u32, u32), MirError> {
        let (mut offsets, mut cursor, mut max_align) = (Vec::new(), start, 1);
        for ty in tys {
            let (size, align) = self.layout(ty, owner)?;
            let at = align_up(cursor, align, owner)?;
            offsets.push(at);
            cursor = at.checked_add(size).filter(|c| *c <= MAX_AGG_BYTES).ok_or_else(|| too_big(owner))?;
            max_align = max_align.max(align);
        }
        Ok((offsets, cursor, max_align))
    }

    // @sace-calls layout
    // @sace-calls place_fields
    // @sace-calls align_up
    // @sace-calls choice_tag_bytes
    /// Field offsets, size and alignment of the record or choice `key`.
    fn plan(&mut self, key: &AggKey) -> Result<AggPlan, MirError> {
        let module = self.module;
        let owner = key.1.as_str();
        if !key.0 {
            let fields = module.records.get(owner).map_or(&[][..], |r| r.fields.as_slice());
            let (offsets, end, align) = self.place_fields(fields.iter().map(|f| &f.ty), 0, owner)?;
            let align = align.max(MIN_AGG_ALIGN);
            return Ok(AggPlan { offsets: vec![offsets], size: align_up(end, align, owner)?.max(align), align });
        }
        let variants = module.choices.get(owner).map_or(&[][..], |c| c.variants.as_slice());
        let tag = choice_tag_bytes(variants.len());
        let mut payload_align = 1;
        for f in variants.iter().flat_map(|v| &v.fields) {
            payload_align = payload_align.max(self.layout(&f.ty, owner)?.1);
        }
        let start = align_up(tag, payload_align, owner)?;
        let (mut offsets, mut end) = (Vec::with_capacity(variants.len()), tag);
        for v in variants {
            let (offs, stop, _) = self.place_fields(v.fields.iter().map(|f| &f.ty), start, owner)?;
            offsets.push(offs);
            end = end.max(stop);
        }
        let align = tag.max(payload_align).max(MIN_AGG_ALIGN);
        Ok(AggPlan { offsets, size: align_up(end, align, owner)?, align })
    }

    // @sace-calls plan
    fn aggregate(&mut self, key: AggKey) -> Result<Layout, MirError> {
        if let Some(layout) = self.layouts.get(&key) {
            return Ok(*layout);
        }
        if !self.visiting.insert(key.clone()) {
            return Err(MirError::Layout(format!("cyclic value aggregate layout involving `{}`", key.1)));
        }
        let plan = self.plan(&key)?;
        self.visiting.remove(&key);
        self.layouts.insert(key, (plan.size, plan.align));
        Ok((plan.size, plan.align))
    }
}

/// Number every choice's variant tags in declaration order (`0, 1, ...`) and index variants
/// by name. Choices are visited in name order, so on a variant-name collision the
/// alphabetically last choice wins, deterministically.
fn number_variants(choices: &mut BTreeMap<String, MirChoice>) -> Result<VariantIndex, MirError> {
    let mut index = VariantIndex::new();
    for (name, choice) in choices {
        for (idx, v) in choice.variants.iter_mut().enumerate() {
            v.tag = i64::try_from(idx).map_err(|_| MirError::Layout(format!("too many variants in `{name}`")))?;
            index.insert(v.name.clone(), (name.clone(), idx));
        }
    }
    Ok(index)
}

/// Recompute every record / choice field offset, size, alignment and tag width of `module`
/// (after a pass re-typed record fields, e.g. `crate::opt::int_narrow`).
///
/// # Errors
/// Returns [`MirError::Layout`] for cyclic or oversized aggregates.
// @sace-calls plan
// @sace-calls choice_tag_bytes
pub fn relayout(module: &mut MirModule) -> Result<(), MirError> {
    let snapshot = module.clone();
    let mut sizer = Sizer { module: &snapshot, layouts: BTreeMap::new(), visiting: BTreeSet::new() };
    for (name, rec) in &mut module.records {
        let plan = sizer.plan(&(false, name.clone()))?;
        for (f, offset) in rec.fields.iter_mut().zip(plan.offsets.into_iter().flatten()) {
            f.offset = offset;
        }
        (rec.size, rec.align) = (plan.size, plan.align);
    }
    for (name, choice) in &mut module.choices {
        let plan = sizer.plan(&(true, name.clone()))?;
        for (v, offsets) in choice.variants.iter_mut().zip(plan.offsets) {
            for (f, offset) in v.fields.iter_mut().zip(offsets) {
                f.offset = offset;
            }
        }
        (choice.size, choice.align, choice.tag_bytes) = (plan.size, plan.align, choice_tag_bytes(choice.variants.len()));
    }
    Ok(())
}

// @sace-calls number_variants
// @sace-calls relayout
/// Number choice variant tags, then lay out every record and choice of `module` (field
/// offsets, sizes, alignments and tag widths). Returns the variant-name index used by
/// `SAL-MIR` lowering.
///
/// # Errors
/// Returns [`MirError::Layout`] for cyclic or oversized aggregates.
pub(crate) fn layout_module(module: &mut MirModule) -> Result<VariantIndex, MirError> {
    let index = number_variants(&mut module.choices)?;
    relayout(module)?;
    Ok(index)
}

// @sace-calls layout
// @sace-calls checked_type_size
// @sace-calls scalar_layout
/// Overflow-checked inline byte size of one value of `ty`, enforcing [`MAX_AGG_BYTES`] through
/// nested arrays, records and choices. An `Own<T>` box is one slot inline, but its pointee `T`
/// must fit the same bound, so `Own<Array<T, N>>` cannot smuggle an oversized array either.
///
/// # Errors
/// Returns [`MirError::Layout`] for oversized (or cyclic) types.
pub fn checked_type_size(module: &MirModule, ty: &MirType, owner: &str) -> Result<u32, MirError> {
    if let MirType::Own(inner) = ty {
        checked_type_size(module, inner, owner)?;
        return Ok(scalar_layout(ty).0);
    }
    let mut sizer = Sizer { module, layouts: BTreeMap::new(), visiting: BTreeSet::new() };
    Ok(sizer.layout(ty, owner)?.0)
}

#[cfg(test)]
mod tests {
    use super::{checked_type_size, layout_module};
    use crate::mir::{
        MirChoice, MirError, MirExpr, MirExprKind, MirField, MirModule, MirStmt, MirType, MirVariant, lower_module_to_mir, verify_mir,
    };
    use sal_core::numeric::IntWidth;
    use sal_core::parse_module;

    fn choice(name: &str, variants: &[(&str, &[MirType])]) -> MirChoice {
        let variants = variants
            .iter()
            .map(|(v, tys)| MirVariant {
                name: (*v).to_string(),
                tag: -1,
                fields: tys.iter().enumerate().map(|(i, ty)| MirField { name: format!("f{i}"), ty: ty.clone(), offset: 0 }).collect(),
            })
            .collect();
        MirChoice { name: name.to_string(), variants, size: 0, align: 0, tag_bytes: 0, origin: crate::mir::MirChoiceOrigin::User }
    }

    // @sace-calls lower_module_to_mir
    #[test]
    fn layouts_number_variants_inline_arrays_and_reject_cycles() -> Result<(), String> {
        let src = "record P\n  x: Int\n  xs: Array<Int, 3>\n  y: Int\nend\nchoice S\n  Dot\n  Box(p: P, k: Int)\nend\nfunction f() returns Int do return 0 end\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let p = mir.records.get("P").ok_or("missing P")?;
        assert_eq!(p.size, 40);
        assert_eq!(p.fields.iter().find(|f| f.name == "y").map(|f| f.offset), Some(32));
        let s = mir.choices.get("S").ok_or("missing S")?;
        assert_eq!(s.size, 56);
        assert_eq!(s.variants.iter().map(|v| (v.name.as_str(), v.tag)).collect::<Vec<_>>(), [("Dot", 0), ("Box", 1)]);
        assert_eq!(s.variants.get(1).map(|v| v.fields.iter().map(|f| f.offset).collect::<Vec<_>>()), Some(vec![8, 48]));
        let cyclic = parse_module("record R\n  next: R\nend\n").map_err(|e| e.to_string())?;
        assert!(matches!(lower_module_to_mir(&cyclic, None), Err(MirError::Layout(_))));
        Ok(())
    }

    // @sace-calls layout_module
    // @sace-calls choice
    #[test]
    fn variant_index_is_declaration_ordered_and_cycles_through_choices_fail() -> Result<(), String> {
        let mut module = MirModule::default();
        let s = choice("S", &[("Dot", &[]), ("Box", &[MirType::Array(Box::new(MirType::Float64), 2)])]);
        module.choices.insert("S".to_string(), s);
        let alone = layout_module(&mut module.clone()).map_err(|e| e.to_string())?;
        assert_eq!(alone.get("Box"), Some(&("S".to_string(), 1)));
        module.choices.insert("T".to_string(), choice("T", &[("Box", &[]), ("Pair", &[MirType::Choice("S".to_string())])]));
        let index = layout_module(&mut module).map_err(|e| e.to_string())?;
        assert_eq!(index.get("Dot"), Some(&("S".to_string(), 0)));
        assert_eq!(index.get("Box"), Some(&("T".to_string(), 0)), "the name-order-last choice wins a collision");
        assert_eq!(index.get("Pair"), Some(&("T".to_string(), 1)));
        assert_eq!(module.choices.get("S").map(|c| c.size), Some(24));
        assert_eq!(module.choices.get("T").map(|c| (c.size, c.variants.iter().map(|v| v.tag).collect::<Vec<_>>())), Some((32, vec![0, 1])));
        let mut cyclic = MirModule::default();
        cyclic.choices.insert("Tree".to_string(), choice("Tree", &[("Leaf", &[]), ("Branch", &[MirType::Choice("Tree".to_string())])]));
        assert!(matches!(layout_module(&mut cyclic), Err(MirError::Layout(_))));
        let mut huge = MirModule::default();
        let big = MirType::Array(Box::new(MirType::Int(IntWidth::Int64)), 1 << 22);
        huge.choices.insert("Huge".to_string(), choice("Huge", &[("H", &[big])]));
        assert!(matches!(layout_module(&mut huge), Err(MirError::Layout(_))));
        Ok(())
    }

    // @sace-calls checked_type_size
    // @sace-calls lower_module_to_mir
    // @sace-calls verify_mir
    /// Neon P0-1: standalone arrays in signatures and locals (bare, nested, boxed in `Own`, or
    /// past `u32`) are bounded by the 16 MiB aggregate limit, not only record / choice fields.
    #[test]
    fn standalone_oversized_arrays_fail_closed_in_signatures_and_locals() -> Result<(), String> {
        let ints = |n: usize| MirType::Array(Box::new(MirType::Int(IntWidth::Int64)), n);
        for ty in ["Array<Int, 536870913>", "Array<Int, 3000000>", "Own<Array<Int, 3000000>>", "Own<Array<Int, 536870913>>"] {
            let module = parse_module(&format!("function f(a: {ty}) returns Int do return 0 end\n")).map_err(|e| e.to_string())?;
            assert!(matches!(lower_module_to_mir(&module, None), Err(MirError::Layout(_))), "param `{ty}` must be rejected");
        }
        let src = parse_module("function f() returns Int do return 0 end\n").map_err(|e| e.to_string())?;
        let base = lower_module_to_mir(&src, None).map_err(|e| e.to_string())?;
        let zero = |ty: &MirType| MirExpr { ty: ty.clone(), kind: MirExprKind::Zero };
        let nested = MirType::Array(Box::new(ints(2_000)), 2_000);
        for ty in [ints(536_870_913), ints(3_000_000), MirType::Own(Box::new(ints(3_000_000))), nested] {
            let (mut ret, mut local) = (base.clone(), base.clone());
            let f = ret.functions.first_mut().ok_or("missing f")?;
            f.ret = ty.clone();
            f.body = vec![MirStmt::Return(Some(zero(&ty)))];
            assert!(matches!(verify_mir(&ret), Err(MirError::Layout(_))), "return {ty:?} must be rejected");
            let f = local.functions.first_mut().ok_or("missing f")?;
            f.body.insert(0, MirStmt::Let { name: "big".to_string(), ty: ty.clone(), value: zero(&ty) });
            assert!(matches!(verify_mir(&local), Err(MirError::Layout(_))), "local {ty:?} must be rejected");
        }
        assert_eq!(checked_type_size(&base, &ints(2_097_152), "f"), Ok(16 * 1024 * 1024));
        assert!(matches!(checked_type_size(&base, &ints(2_097_153), "f"), Err(MirError::Layout(_))));
        Ok(())
    }
}

#[cfg(test)]
mod compact_layout_tests {
    use crate::mir::{MirModule, ScalarRepr, lower_module_to_mir};
    use sal_core::parse_module;
    use std::fmt::Write as _;

    // @sace-calls lower_module_to_mir
    fn lower(src: &str) -> Result<MirModule, String> {
        let module = parse_module(src).map_err(|e| e.to_string())?;
        lower_module_to_mir(&module, None).map_err(|e| e.to_string())
    }

    /// `choice <name>` with `n` payload-less variants `<name>0..`.
    fn plain_choice(name: &str, n: usize) -> String {
        let mut out = format!("choice {name}\n");
        for i in 0..n {
            let _ = writeln!(out, "  {name}{i}");
        }
        out + "end\n"
    }

    // @sace-calls lower
    // @sace-calls plain_choice
    /// Choice tags are `u8` up to 256 variants and `u16` beyond; payloads align past the tag.
    #[test]
    fn choice_tags_are_one_or_two_bytes_and_payloads_align_after_them() -> Result<(), String> {
        let src = format!(
            "{}{}{}choice Opt\n  NoInt\n  SomeInt(v: Int)\nend\nfunction f() returns Int do return 0 end\n",
            plain_choice("Tri", 3),
            plain_choice("Full", 256),
            plain_choice("Wide", 257)
        );
        let mir = lower(&src)?;
        let shape = |n: &str| mir.choices.get(n).map(|c| (c.tag_bytes, c.size, c.align));
        assert_eq!(shape("Tri"), Some((1, 1, 1)));
        assert_eq!(shape("Full"), Some((1, 1, 1)), "256 variants still fit a u8 tag");
        assert_eq!(shape("Wide"), Some((2, 2, 2)), "257 variants need a u16 tag");
        assert_eq!(mir.choices.get("Wide").map(super::super::MirChoice::tag_repr), Some(ScalarRepr::I16));
        assert_eq!(shape("Opt"), Some((1, 16, 8)));
        let opt = mir.choices.get("Opt").ok_or("missing Opt")?;
        assert_eq!(opt.variants.get(1).and_then(|v| v.fields.first()).map(|f| f.offset), Some(8));
        Ok(())
    }

    // @sace-calls lower
    /// `Bool` is one byte: Bool-only records, `Option<Bool>` and nested policy choices pack
    /// into a few bytes, and an `Int` after Bools still aligns to 8.
    #[test]
    fn bools_take_one_byte_and_pack_records_choices_and_arrays() -> Result<(), String> {
        let mir = lower(
            "record Flags\n  a: Bool\n  b: Bool\n  c: Bool\n  n: Int\nend\n\
             record FieldBits\n  rd: Bool\n  wr: Bool\n  ad: Bool\nend\n\
             record Empty\nend\n\
             choice FieldPolicy\n  Unset\n  Fixed(on: Bool)\n  Bits(bits: FieldBits)\nend\n\
             choice PolicyFold\n  NoFold\n  SomeFold(p: FieldPolicy)\nend\n\
             choice OptBool\n  NoBool\n  SomeBool(v: Bool)\nend\n\
             record Opts\n  xs: Array<OptBool, 3>\nend\n\
             function f() returns Int do return 0 end\n",
        )?;
        let rec = |n: &str| mir.records.get(n).map(|r| (r.size, r.align, r.fields.iter().map(|f| f.offset).collect::<Vec<_>>()));
        let ch = |n: &str| mir.choices.get(n).map(|c| (c.size, c.align));
        assert_eq!(rec("Flags"), Some((16, 8, vec![0, 1, 2, 8])));
        assert_eq!(rec("FieldBits"), Some((3, 1, vec![0, 1, 2])));
        assert_eq!(rec("Empty"), Some((1, 1, vec![])));
        assert_eq!(ch("OptBool"), Some((2, 1)));
        assert_eq!(rec("Opts"), Some((6, 1, vec![0])));
        assert_eq!(ch("FieldPolicy"), Some((4, 1)));
        assert_eq!(ch("PolicyFold"), Some((5, 1)));
        let policy = mir.choices.get("FieldPolicy").ok_or("missing FieldPolicy")?;
        assert!(policy.variants.iter().flat_map(|v| &v.fields).all(|f| f.offset == 1), "payloads follow the 1-byte tag");
        Ok(())
    }
}
