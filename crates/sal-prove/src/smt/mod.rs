//! `FIR` -> SMT-LIB2 encoding, persistent solver workers, and model decoding.
//!
//! [`flatten`] lowers one function or law into *contexts* (shared declarations and
//! assumptions) with one *goal* per obligation site; a [`Dialect`] supplies the scalar sorts
//! and primitive encodings: [`encode_bv::BvDialect`] (`QF_ABV`, exact two's-complement
//! bit-vectors, accepted by both Bitwuzla and Z3) or [`encode_lia::LiaDialect`] (`QF_LIA`,
//! exact integers for linear obligations, Z3 only). Records and tuples flatten to their scalar
//! leaves, a choice to a tag plus every variant's payload, a fixed array to its elements, and
//! a slice to a length plus one SMT array per element leaf, and a `FIR` 3.2 sequence to a
//! length, an offset and one element array ([`encode_seq`], `LIA` only).

pub mod diffcheck;
pub mod encode_bv;
pub mod encode_lia;
pub mod encode_seq;
pub mod flatten;
mod flatten_call;
pub mod model;
pub mod pool;
pub mod sexpr;
pub mod term_eval;
pub mod vc;
pub mod worker;

use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirModule, FirPrim, FirType};

/// Version of the encoder: part of every proof-cache key.
pub const ENCODER_VERSION: &str = "sal-smt-encoder/1";

/// Which SMT dialect a query uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SmtLogic {
    Bv,
    Lia,
}

impl SmtLogic {
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Bv => "QF_ABV",
            Self::Lia => "QF_ALIA",
        }
    }
}

/// Sort of one flattened scalar leaf.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeafSort {
    Bool,
    Int(IntWidth),
    /// An SMT array from 64-bit indices to `Bool` (`None`) or an integer width.
    Arr(Option<IntWidth>),
    /// An exact `Decimal` (the fixed-point integer `value * 10^28`; `Int` in `LIA` only).
    Dec,
}

/// One scalar leaf: an SMT term and its sort.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Leaf {
    pub term: String,
    pub sort: LeafSort,
}

/// Deliberately broken encodings, for red-team tests that the differential check and the
/// replay tripwire catch them. All `false` in production.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EncoderBugs {
    /// Euclidean (floor-style) signed `/` and `%` instead of SAL's truncation.
    pub euclid_div: bool,
    /// Shift counts taken modulo the width and `CountOk` always true.
    pub mod_width_shift: bool,
    /// `a and b` checks `b`'s obligations without assuming `a` (eager evaluation).
    pub eager_and: bool,
}

/// Why an obligation could not be encoded (it stays unknown).
pub type EncodeError = String;

/// Why the bit-vector dialect rejects an owner that computes with `Decimal` values.
pub const DEC_NEEDS_LIA: &str = "exact `Decimal` arithmetic needs the linear-integer dialect (Z3)";

/// Why the bit-vector dialect rejects an owner that holds `List` / `Bytes` / `String` values.
pub const SEQ_NEEDS_LIA: &str = "`FIR` 3.2 sequences need the linear-integer dialect (Z3)";

/// Why no dialect encodes an owner that reaches a recursive `FIR` 3.3 record / choice (it has no
/// finite flat layout) or a recursive call cycle (inlining has no bound and assuming a callee's
/// own `ensures` needs a termination argument): only the Lean stage can discharge it.
pub const RECURSION_NEEDS_LEAN: &str = "recursive ADT / recursive function requires Lean";

/// Scalar sorts, literals and primitive encodings of one SMT dialect.
pub trait Dialect {
    fn logic(&self) -> SmtLogic;
    /// SMT sort of an integer width.
    fn int_sort(&self, w: IntWidth) -> String;
    /// Literal `v` (already in range) of width `w`.
    fn lit(&self, v: i128, w: IntWidth) -> String;
    /// Constraint every declared constant of width `w` needs (`None`: none).
    fn domain(&self, term: &str, w: IntWidth) -> Option<String>;
    /// A slice index as a 64-bit array index term.
    fn index64(&self, term: &str, w: IntWidth) -> String;
    /// The encoding of a scalar primitive (operands carry their sorts).
    ///
    /// # Errors
    /// The primitive is outside this dialect (e.g. bitwise operations in `LIA`).
    fn prim(&self, op: FirPrim, args: &[Leaf], bugs: EncoderBugs) -> Result<String, EncodeError>;
    /// A `Decimal` literal given as its fixed-point integer text (an optional `-`, then digits).
    ///
    /// # Errors
    /// The dialect has no exact `Decimal` encoding (the default).
    fn dec_lit(&self, _fixed: &str) -> Result<String, EncodeError> {
        Err(DEC_NEEDS_LIA.to_string())
    }
    /// Constraint every declared `Decimal` constant needs: it is a `Decimal128` (`None`: none).
    fn dec_domain(&self, _term: &str) -> Option<String> {
        None
    }
}

/// SMT-LIB comparison term for `op` given dialect-specific `(lt, le, gt, ge)` operators.
#[must_use]
pub(super) fn smt_cmp(op: FirCmp, (lt, le, gt, ge): (&str, &str, &str, &str), a: &str, b: &str) -> String {
    match op {
        FirCmp::Eq => format!("(= {a} {b})"),
        FirCmp::Ne => format!("(not (= {a} {b}))"),
        FirCmp::Lt => format!("({lt} {a} {b})"),
        FirCmp::Le => format!("({le} {a} {b})"),
        FirCmp::Gt => format!("({gt} {a} {b})"),
        FirCmp::Ge => format!("({ge} {a} {b})"),
    }
}

/// SMT sort of a leaf in `d`.
#[must_use]
pub fn leaf_sort_text(d: &dyn Dialect, s: LeafSort) -> String {
    let idx = d.int_sort(IntWidth::Int64);
    match s {
        LeafSort::Bool => "Bool".to_string(),
        LeafSort::Int(w) => d.int_sort(w),
        LeafSort::Dec => "Int".to_string(),
        LeafSort::Arr(None) => format!("(Array {idx} Bool)"),
        LeafSort::Arr(Some(w)) => format!("(Array {idx} {})", d.int_sort(w)),
    }
}

/// Flattened leaf sorts of a value of `ty`, in layout order.
///
/// # Errors
/// An unknown record / choice, a fixed array over 256 elements, or a slice of slices.
// @sace-calls seq_layout
pub fn layout(fir: &FirModule, ty: &FirType) -> Result<Vec<LeafSort>, EncodeError> {
    Ok(match ty {
        FirType::Unit => Vec::new(),
        FirType::Bool => vec![LeafSort::Bool],
        FirType::Int(w) => vec![LeafSort::Int(*w)],
        FirType::Decimal => vec![LeafSort::Dec],
        FirType::Record(n) => {
            let r = fir.records.get(n).ok_or_else(|| format!("unknown record {n}"))?;
            r.fields.iter().map(|(_, t)| layout(fir, t)).collect::<Result<Vec<_>, _>>()?.concat()
        }
        FirType::Choice(n) => {
            let c = fir.choices.get(n).ok_or_else(|| format!("unknown choice {n}"))?;
            let mut out = vec![LeafSort::Int(IntWidth::Int64)];
            for v in &c.variants {
                for (_, t) in &v.fields {
                    out.extend(layout(fir, t)?);
                }
            }
            out
        }
        FirType::Array(t, n) if *n <= 256 => layout(fir, t)?.repeat(*n),
        FirType::Array(..) => return Err("fixed array over 256 elements".to_string()),
        FirType::Slice(t) => {
            let mut out = vec![LeafSort::Int(IntWidth::Int64)];
            for s in layout(fir, t)? {
                match s {
                    LeafSort::Bool => out.push(LeafSort::Arr(None)),
                    LeafSort::Int(w) => out.push(LeafSort::Arr(Some(w))),
                    LeafSort::Arr(_) => return Err("slice of slices".to_string()),
                    LeafSort::Dec => return Err("slice of `Decimal`".to_string()),
                }
            }
            out
        }
        FirType::Tuple(ts) => ts.iter().map(|t| layout(fir, t)).collect::<Result<Vec<_>, _>>()?.concat(),
        FirType::List(_) | FirType::Bytes | FirType::String => encode_seq::seq_layout(ty)?,
    })
}
