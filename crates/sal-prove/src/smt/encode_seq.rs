//! `FIR` 3.2 sequences (`List<T>`, `Bytes`, `String`) in the linear-integer dialect (Z3 only).
//!
//! A sequence is three leaves: its length, an offset, and one SMT array of elements; element `k`
//! is `(select arr (+ off k))`. Every declared sequence has offset `0` (any sequence is one), so
//! only `seqSlice` moves the offset: a slice shares its source's array, which keeps `push`,
//! `set`, `get` and `slice` quantifier-free. Element-wise `==` is the one bounded quantifier
//! (`forall k in 0..len`), which the in-process evaluator expands for the differential check.
//!
//! An element read from an `Int(w)` sequence is asserted in `w`'s range only under the path
//! that reaches it (with every earlier check true): asserted unconditionally, the range of a
//! value pushed after a failed overflow check would hide that check's counterexample.

use super::flatten::{Enc, Encoder, smt_and};
use super::{EncodeError, Leaf, LeafSort, SEQ_NEEDS_LIA, SmtLogic};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirModule, FirPrim, FirType};
use std::collections::BTreeSet;

/// The bound variable of element-wise equality (no declared constant has this name).
const SEQ_BOUND: &str = "seq_k";

/// Element type of a sequence type (`UInt8` for `Bytes` / `String`).
#[must_use]
pub fn seq_elem_ty(ty: &FirType) -> Option<FirType> {
    match ty {
        FirType::Bytes | FirType::String => Some(FirType::Int(IntWidth::UInt8)),
        FirType::List(e) => Some((**e).clone()),
        _ => None,
    }
}

/// Leaf sorts of a sequence: length, offset, elements.
///
/// # Errors
/// Elements that are not integers or `Bool` (`FIR` 3.2 lowers no others).
pub fn seq_layout(ty: &FirType) -> Result<Vec<LeafSort>, EncodeError> {
    let arr = match seq_elem_ty(ty) {
        Some(FirType::Bool) => LeafSort::Arr(None),
        Some(FirType::Int(w)) => LeafSort::Arr(Some(w)),
        _ => return Err(format!("a sequence of {ty:?} elements")),
    };
    Ok(vec![LeafSort::Int(IntWidth::Int64), LeafSort::Int(IntWidth::Int64), arr])
}

/// `true` if a value of `ty` holds a sequence (so only the `LIA` dialect encodes it).
#[must_use]
pub fn seq_in_type(fir: &FirModule, ty: &FirType, seen: &mut BTreeSet<String>) -> bool {
    match ty {
        FirType::List(_) | FirType::Bytes | FirType::String => true,
        FirType::Array(t, _) | FirType::Slice(t) => seq_in_type(fir, t, seen),
        FirType::Tuple(ts) => ts.iter().any(|t| seq_in_type(fir, t, seen)),
        FirType::Record(n) => seen.insert(n.clone()) && fir.records.get(n).is_some_and(|r| r.fields.iter().any(|(_, t)| seq_in_type(fir, t, seen))),
        FirType::Choice(n) => {
            seen.insert(n.clone()) && fir.choices.get(n).is_some_and(|c| c.variants.iter().flat_map(|v| &v.fields).any(|(_, t)| seq_in_type(fir, t, seen)))
        }
        _ => false,
    }
}

/// `off + k`, folded when the offset is the literal `0`.
fn seq_at(off: &str, k: &str) -> String {
    if off == "0" { k.to_string() } else { format!("(+ {off} {k})") }
}

/// The length, offset and element array of an encoded sequence.
fn seq_parts(e: &Enc) -> Result<(&str, &str, &Leaf), EncodeError> {
    match e.leaves.as_slice() {
        [len, off, arr] => Ok((len.term.as_str(), off.term.as_str(), arr)),
        _ => Err(format!("sequence layout of {:?}", e.ty)),
    }
}

/// The single leaf term of a scalar operand.
fn seq_scalar(e: &Enc) -> Result<&str, EncodeError> {
    e.leaves.first().map(|l| l.term.as_str()).ok_or_else(|| "scalar sequence operand".to_string())
}

impl Encoder<'_> {
    // @sace-calls seq_in_type
    /// Fails in the bit-vector dialect when a value of `ty` holds a sequence.
    pub(super) fn seq_dialect(&self, ty: &FirType) -> Result<(), EncodeError> {
        let seq = || seq_in_type(self.fir, ty, &mut BTreeSet::new());
        if self.d.logic() == SmtLogic::Bv && seq() { Err(SEQ_NEEDS_LIA.to_string()) } else { Ok(()) }
    }

    // @sace-calls seq_layout
    // @sace-calls leaf_sort_text
    /// The empty sequence of `ty` (`None`: not a sequence type): length and offset `0` over the
    /// constant all-zero array, a determined value (unlike a fresh array), so the differential
    /// check also evaluates `listNew()` and string literals.
    pub(super) fn seq_zero(&self, ty: &FirType) -> Option<Result<Vec<Leaf>, EncodeError>> {
        seq_elem_ty(ty)?;
        Some(seq_layout(ty).map(|sorts| {
            let fill = match sorts.get(2) { Some(LeafSort::Arr(Some(w))) => self.d.lit(0, *w), _ => "false".to_string() };
            sorts.into_iter().map(|s| match s {
                LeafSort::Arr(_) => Leaf { term: format!("((as const {}) {fill})", super::leaf_sort_text(self.d, s)), sort: s },
                _ => Leaf { term: self.d.lit(0, IntWidth::Int64), sort: s },
            }).collect()
        }))
    }

    // @sace-calls seq_parts
    // @sace-calls seq_scalar
    // @sace-calls seq_at
    // @sace-calls seq_elem_ty
    // @sace-calls define
    // @sace-calls domain
    /// A sequence primitive over evaluated operands `vs` (whose no-trap condition is `ok`).
    ///
    /// # Errors
    /// The bit-vector dialect, or ill-shaped operands (an encoder invariant violation).
    pub(super) fn enc_seq_prim(&mut self, op: FirPrim, vs: &[Enc], ok: &str) -> Result<(Vec<Leaf>, FirType), EncodeError> {
        if self.d.logic() != SmtLogic::Lia {
            return Err(SEQ_NEEDS_LIA.to_string());
        }
        let i64s = LeafSort::Int(IntWidth::Int64);
        let int = |term: String| Leaf { term, sort: i64s };
        let boolean = |term: String| (vec![Leaf { term, sort: LeafSort::Bool }], FirType::Bool);
        Ok(match (op, vs) {
            (FirPrim::SeqLen, [s]) => (vec![int(seq_parts(s)?.0.to_string())], FirType::Int(IntWidth::Int64)),
            (FirPrim::SeqIndexOk, [s, i]) => {
                let (len, i) = (seq_parts(s)?.0, seq_scalar(i)?);
                boolean(format!("(and (<= 0 {i}) (< {i} {len}))"))
            }
            (FirPrim::SeqSliceOk, [s, a, b]) => {
                let (len, a, b) = (seq_parts(s)?.0, seq_scalar(a)?, seq_scalar(b)?);
                boolean(format!("(and (<= 0 {a}) (<= {a} {b}) (<= {b} {len}))"))
            }
            (FirPrim::SeqGet, [s, i]) => {
                let (_, off, arr) = seq_parts(s)?;
                let elem = seq_elem_ty(&s.ty).ok_or("seqGet on a non-sequence")?;
                let sort = if let FirType::Int(w) = elem { LeafSort::Int(w) } else { LeafSort::Bool };
                let got = self.define(Leaf { term: format!("(select {} {})", arr.term, seq_at(off, seq_scalar(i)?)), sort });
                if let LeafSort::Int(w) = sort
                    && let Some(range) = self.d.domain(&got.term, w)
                {
                    let mut guard = self.path.clone();
                    guard.push(ok.to_string());
                    self.asserts.push(format!("(=> {} {range})", smt_and(&guard)));
                }
                (vec![got], elem)
            }
            (FirPrim::SeqSet, [s, i, v]) => {
                let (len, off, arr) = seq_parts(s)?;
                let (i, v) = (seq_scalar(i)?, seq_scalar(v)?);
                let stored = format!("(ite (and (<= 0 {i}) (< {i} {len})) (store {} {} {v}) {})", arr.term, seq_at(off, i), arr.term);
                (vec![int(len.to_string()), int(off.to_string()), Leaf { term: stored, sort: arr.sort }], s.ty.clone())
            }
            (FirPrim::SeqPush, [s, v]) => {
                let (len, off, arr) = seq_parts(s)?;
                let stored = format!("(store {} {} {})", arr.term, seq_at(off, len), seq_scalar(v)?);
                (vec![int(format!("(+ {len} 1)")), int(off.to_string()), Leaf { term: stored, sort: arr.sort }], s.ty.clone())
            }
            (FirPrim::SeqSlice, [s, a, b]) => {
                let (_, off, arr) = seq_parts(s)?;
                let (a, b) = (seq_scalar(a)?, seq_scalar(b)?);
                (vec![int(format!("(- {b} {a})")), int(seq_at(off, a)), arr.clone()], s.ty.clone())
            }
            (FirPrim::SeqEq, [x, y]) => {
                let ((lx, ox, ax), (ly, oy, ay)) = (seq_parts(x)?, seq_parts(y)?);
                let k = SEQ_BOUND;
                let same = format!("(= (select {} {}) (select {} {}))", ax.term, seq_at(ox, k), ay.term, seq_at(oy, k));
                boolean(format!("(and (= {lx} {ly}) (forall (({k} Int)) (=> (and (<= 0 {k}) (< {k} {lx})) {same})))"))
            }
            _ => return Err(format!("{op:?} on {} operand(s) is not a sequence primitive", vs.len())),
        })
    }
}
