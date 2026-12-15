//! Small-aggregate SSA returns of `internal` LLVM helpers.
//!
//! A plain record or choice of at most 32 bytes (no `Decimal`, `Own` box or view) whose
//! value flattens into at most [`LL_MAX_LANES`] non-overlapping scalar lanes returns as the
//! typed struct `{ T0, T1, .. }` of those lanes in their in-memory classes (`i8` for a
//! `Bool` or a `u8` tag, `i32` for a `UInt32`, ...; a lone lane as the bare scalar). The
//! callee builds the value in its zeroed return slot and `insertvalue`s each lane loaded at
//! its exact width; the caller `extractvalue`s each lane and stores it straight into the
//! destination at its `SAL-MIR` offset, so no sub-word field is ever packed into one integer.
//!
//! A choice flattens to its tag plus the union of every variant's lanes, provided variants
//! agree on the class of each shared offset and no lanes overlap; a variant's dead lanes are
//! the slot's deterministic zeros. Only a remaining 1..=16 byte plain aggregate (e.g. `Result<Int, Bool>`
//! with an `i64` and an `i8` payload at one offset) falls back to an opaque zero-padded
//! `i64` / `{ i64, i64 }` copied through a staging slot.

use super::func::FnEmitter;
use super::scalar_llvm;
use sal_mir::mir::secret_scrub::SecretQual;
use sal_mir::mir::{MirModule, MirType, ScalarRepr};
use std::collections::BTreeMap;

/// Most scalar lanes a typed small-aggregate return may carry.
const LL_MAX_LANES: usize = 4;

/// SSA return shape of an `internal` function returning a small plain aggregate.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct LlSmallRet {
    /// LLVM return type: a lane struct `{ i8, i32 }`, one bare lane, or opaque `i64` / `{ i64, i64 }`.
    pub ty: String,
    /// `(byte offset, memory class)` of each lane in offset order; empty for the opaque fallback.
    pub lanes: Vec<(u32, ScalarRepr)>,
    /// Bytes of the zeroed return slot, aligned to 16 for slots of at least 16 bytes.
    pub slot: u32,
}

// @sace-calls ll_flat_lanes
/// Append the scalar lanes of a value of `ty` stored at `base` to `out`; `false` when `ty`
/// holds a view, too many lanes, or a choice whose variants disagree on a lane's class.
fn ll_flat_lanes(mir: &MirModule, ty: &MirType, base: u32, out: &mut Vec<(u32, ScalarRepr)>) -> bool {
    if out.len() > LL_MAX_LANES {
        return false;
    }
    match ty {
        MirType::Record(n) => mir
            .records
            .get(n)
            .is_some_and(|r| r.fields.iter().all(|f| ll_flat_lanes(mir, &f.ty, base + f.offset, out))),
        MirType::Array(elem, len) if *len <= LL_MAX_LANES => {
            let stride = mir.size_of(elem);
            (0..u32::try_from(*len).unwrap_or(0)).all(|i| ll_flat_lanes(mir, elem, base + i * stride, out))
        }
        MirType::Choice(n) => {
            let Some(c) = mir.choices.get(n) else {
                return false;
            };
            out.push((base, c.tag_repr()));
            let mut union = BTreeMap::new();
            for v in &c.variants {
                let mut lanes = Vec::new();
                if !v.fields.iter().all(|f| ll_flat_lanes(mir, &f.ty, base + f.offset, &mut lanes)) {
                    return false;
                }
                if lanes.into_iter().any(|(at, repr)| *union.entry(at).or_insert(repr) != repr) {
                    return false;
                }
            }
            out.extend(union);
            true
        }
        _ if ty.is_aggregate() => false,
        _ => ty.mem_repr().is_some_and(|repr| {
            out.push((base, repr));
            true
        }),
    }
}

// @sace-calls ll_flat_lanes
// @sace-calls scalar_llvm
// @sace-calls type_holds_secret
// @sace-calls has_secret
/// SSA return shape for a small plain aggregate `ty` (1..=32 bytes holding no `Decimal`
/// handle, `Own` box, view or `Secret`), or `None` when it must return through `sret`: a
/// secret result (a `Secret` field, or a result qualified `Secret` itself, `ret_qual`) is
/// never staged in an unscrubbed callee slot and returned as SSA lanes.
pub(crate) fn small_agg_ret(mir: &MirModule, ty: &MirType, ret_qual: &SecretQual) -> Option<LlSmallRet> {
    let secret = ret_qual.has_secret() || sal_mir::mir::secret_scrub::type_holds_secret(mir, ty);
    if !matches!(ty, MirType::Record(_) | MirType::Choice(_)) || mir.contains_decimal(ty) || mir.needs_drop(ty) || mir.holds_view(ty) || secret {
        return None;
    }
    let slot = match mir.size_of(ty) {
        1..=8 => 8,
        9..=16 => 16,
        17..=32 => 32,
        _ => return None,
    };
    let mut lanes = Vec::new();
    let limit = if slot > 16 { 3 } else { LL_MAX_LANES };
    if ll_flat_lanes(mir, ty, 0, &mut lanes) && (1..=limit).contains(&lanes.len()) {
        lanes.sort_by_key(|lane| lane.0);
        if lanes.windows(2).all(|w| matches!(w, [(a, r), (b, _)] if a + r.bytes() <= *b)) {
            let tys: Vec<&str> = lanes.iter().map(|lane| scalar_llvm(lane.1)).collect();
            let ty = if let [one] = tys.as_slice() { (*one).to_string() } else { format!("{{ {} }}", tys.join(", ")) };
            return Some(LlSmallRet { ty, lanes, slot });
        }
    }
    if slot > 16 {
        return None;
    }
    let ty = if slot == 8 { "i64" } else { "{ i64, i64 }" };
    Some(LlSmallRet { ty: ty.to_string(), lanes: Vec::new(), slot })
}

impl FnEmitter<'_> {
    // @sace-calls scalar_llvm
    /// `ret` the small aggregate built in the zeroed `slot`: each lane loaded at its exact
    /// width and `insertvalue`d (or the opaque padded words loaded whole).
    pub(super) fn ll_ret_small(&mut self, sr: &LlSmallRet, slot: &str) {
        if sr.lanes.is_empty() {
            let v = self.assign(&format!("load {}, ptr {slot}, align 8", sr.ty));
            self.emit(&format!("ret {} {v}", sr.ty));
            return;
        }
        let mut acc = "poison".to_string();
        for (idx, &(off, repr)) in sr.lanes.iter().enumerate() {
            let at = self.gep(slot, off);
            let lane = self.assign(&format!("load {}, ptr {at}, align {}", scalar_llvm(repr), repr.bytes()));
            acc = if sr.lanes.len() == 1 {
                lane
            } else {
                self.assign(&format!("insertvalue {} {acc}, {} {lane}, {idx}", sr.ty, scalar_llvm(repr)))
            };
        }
        self.emit(&format!("ret {} {acc}", sr.ty));
    }

    // @sace-calls scalar_llvm
    /// Store the SSA result `v` of a small-aggregate call into `dst` (`size` / `align` of the
    /// aggregate): each lane `extractvalue`d and stored at its offset, or the opaque words
    /// staged in a padded slot and copied for exactly `size` bytes.
    pub(super) fn ll_store_small(&mut self, sr: &LlSmallRet, v: &str, dst: &str, size: u32, align: u32) {
        if sr.lanes.is_empty() {
            let slot = self.ll_byte_slot(sr.slot);
            self.emit(&format!("store {} {v}, ptr {slot}, align 8", sr.ty));
            self.ll_memcpy_bytes(dst, &slot, size, align);
            return;
        }
        for (idx, &(off, repr)) in sr.lanes.iter().enumerate() {
            let lane = if sr.lanes.len() == 1 { v.to_string() } else { self.assign(&format!("extractvalue {} {v}, {idx}", sr.ty)) };
            let at = self.gep(dst, off);
            self.emit(&format!("store {} {lane}, ptr {at}, align {}", scalar_llvm(repr), repr.bytes()));
        }
    }
}
