//! Executable `law` harnesses for property testing (`sal test`).
//!
//! [`lower_law_harnesses_to_mir`] reuses the spec view's clause predicates
//! (`__sal_law#<law>#req#<i>` / `#ens#<i>`, see [`crate::spec`]) and adds one harness function
//! per law whose parameters can be generated ([`PropShape`]):
//!
//! ```text
//! function __sal_law_prop_<law>(__sal_words: Array<Int, N>) returns Int
//!   let p0 = <decode words of parameter 0> ...     -- layout of `prop_shape`
//!   if not req#0(p0, ...) return 1 end ...          -- LAW_PROP_DISCARD
//!   if not ens#0(p0, ...) return 2 end ...          -- LAW_PROP_FAIL_BASE + clause index
//!   return 0                                        -- LAW_PROP_PASS
//! end
//! ```
//!
//! All words arrive in one by-reference `Int` array (`N = max(words, 1)`), so laws of any
//! arity share one native calling convention. Decoding never traps on words produced by
//! `sal-prop` (narrow integers are checked casts of in-range words, `UInt64` is rebuilt from its
//! bit pattern), so any trap while a harness runs comes from the law itself.

use super::prop_shape::{PROP_MAX_WORDS, PropShape};
use super::{
    MirArg, MirArm, MirDecFrame, MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirParam, MirPattern, MirPlace,
    MirStmt, MirType, lower_module_to_mir, verify_mir,
};
use crate::spec::{MirLaw, spec_law_predicates};
use sal_core::ast::{BinOp, Item, LawProof, Module, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;

/// Name prefix of a law harness function (followed by the law name, `::` spelled `__`).
pub const LAW_PROP_FN_PREFIX: &str = "__sal_law_prop_";

/// Name of the harness's word-array parameter.
pub const LAW_PROP_WORDS_PARAM: &str = "__sal_words";

/// Harness result: every `ensures` clause held.
pub const LAW_PROP_PASS: i64 = 0;

/// Harness result: a `requires` clause was false (the input is skipped).
pub const LAW_PROP_DISCARD: i64 = 1;

/// Harness result base: `LAW_PROP_FAIL_BASE + i` when `ensures` clause `i` was false.
pub const LAW_PROP_FAIL_BASE: i64 = 2;

/// One property-testable law.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LawHarness {
    /// Qualified law name.
    pub law: String,
    /// MIR name of the harness function.
    pub function: String,
    pub params: Vec<(String, PropShape)>,
    /// Total input words (the array parameter has `max(words, 1)` elements).
    pub words: usize,
    /// Number of `ensures` clauses.
    pub ensures: usize,
    pub proof: LawProof,
}

impl LawHarness {
    /// Length of the harness's word-array parameter.
    #[must_use]
    pub fn word_array_len(&self) -> usize {
        self.words.max(1)
    }
}

/// A law with a harness, or one whose parameters cannot be generated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LawHarnessEntry {
    Ready(LawHarness),
    Unsupported { law: String, reason: String },
}

const fn prop_i64() -> MirType {
    MirType::Int(IntWidth::Int64)
}

fn prop_int_lit(v: i128, ty: MirType) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Int(v))
}

fn prop_local(name: &str, ty: MirType) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Local(name.to_string()))
}

fn prop_binary(op: BinOp, lhs: MirExpr, rhs: MirExpr, ty: MirType) -> MirExpr {
    MirExpr::new(ty, MirExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) })
}

/// The MIR type of a generatable shape.
fn prop_mir_type(shape: &PropShape) -> MirType {
    match shape {
        PropShape::Unit => MirType::Unit,
        PropShape::Bool => MirType::Bool,
        PropShape::Int(w) => MirType::Int(*w),
        PropShape::Record { name, .. } => MirType::Record(name.clone()),
        PropShape::Choice { name, .. } => MirType::Choice(name.clone()),
        PropShape::Array(elem, n) => MirType::Array(Box::new(prop_mir_type(elem)), *n),
        PropShape::Slice(elem, _) => MirType::Slice(Box::new(prop_mir_type(elem))),
    }
}

/// Builds harness statements that decode the word array into typed values.
struct HarnessBuilder {
    words_ty: MirType,
    temps: usize,
}

impl HarnessBuilder {
    // @sace-calls prop_int_lit
    // @sace-calls prop_local
    /// `__sal_words[index]`.
    fn word(&self, index: usize) -> MirExpr {
        let index = prop_int_lit(i128::try_from(index).unwrap_or(i128::MAX), prop_i64());
        let array = prop_local(LAW_PROP_WORDS_PARAM, self.words_ty.clone());
        MirExpr::new(prop_i64(), MirExprKind::ArrayGet { array: Box::new(array), index: Box::new(index) })
    }

    fn fresh(&mut self) -> String {
        self.temps += 1;
        format!("__sal_t{}", self.temps)
    }

    // @sace-calls word
    // @sace-calls fresh
    // @sace-calls prop_binary
    // @sace-calls prop_int_lit
    // @sace-calls prop_local
    /// A `UInt64` from its two's-complement word: `(w & MAX) as UInt64`, plus `2^63` if `w < 0`.
    fn uint64(&mut self, index: usize, out: &mut Vec<MirStmt>) -> MirExpr {
        let u64_ty = MirType::Int(IntWidth::UInt64);
        let low = prop_binary(BinOp::BitAnd, self.word(index), prop_int_lit(i128::from(i64::MAX), prop_i64()), prop_i64());
        let name = self.fresh();
        out.push(MirStmt::Let { name: name.clone(), ty: u64_ty.clone(), value: MirExpr::new(u64_ty.clone(), MirExprKind::Cast(Box::new(low))) });
        let high = prop_binary(BinOp::Add, prop_local(&name, u64_ty.clone()), prop_int_lit(1i128 << 63, u64_ty.clone()), u64_ty.clone());
        let place = MirPlace { local: name.clone(), fields: Vec::new(), ty: u64_ty.clone() };
        out.push(MirStmt::If {
            cond: prop_binary(BinOp::Lt, self.word(index), prop_int_lit(0, prop_i64()), MirType::Bool),
            then_body: vec![MirStmt::Assign { place, value: high }],
            else_body: Vec::new(),
        });
        prop_local(&name, u64_ty)
    }

    // @sace-calls word
    // @sace-calls uint64
    // @sace-calls choice
    // @sace-calls prop_binary
    // @sace-calls prop_int_lit
    // @sace-calls prop_mir_type
    /// The value of `shape` starting at word `*cursor` (advancing it); helper statements are
    /// appended to `out`.
    fn value(&mut self, shape: &PropShape, cursor: &mut usize, out: &mut Vec<MirStmt>) -> MirExpr {
        let ty = prop_mir_type(shape);
        match shape {
            PropShape::Unit => MirExpr::new(ty, MirExprKind::Zero),
            PropShape::Bool => {
                *cursor += 1;
                prop_binary(BinOp::Ne, self.word(*cursor - 1), prop_int_lit(0, prop_i64()), ty)
            }
            PropShape::Int(w) => {
                *cursor += 1;
                match w {
                    IntWidth::Int64 => self.word(*cursor - 1),
                    IntWidth::Int128 | IntWidth::UInt128 => {
                        let extend = |word| MirExpr::new(ty.clone(), MirExprKind::Cast(Box::new(word)));
                        let lo = extend(self.uint64(*cursor - 1, out));
                        let hi = extend(self.uint64(*cursor, out));
                        *cursor += 1;
                        let shifted = prop_binary(BinOp::Shl, hi, prop_int_lit(64, ty.clone()), ty.clone());
                        prop_binary(BinOp::BitOr, shifted, lo, ty)
                    }
                    IntWidth::UInt64 => self.uint64(*cursor - 1, out),
                    _ => MirExpr::new(ty, MirExprKind::Cast(Box::new(self.word(*cursor - 1)))),
                }
            }
            PropShape::Record { name, fields } => {
                let fields = fields.iter().map(|(n, s)| (n.clone(), self.value(s, cursor, out))).collect();
                MirExpr::new(ty, MirExprKind::Record { name: name.clone(), fields })
            }
            PropShape::Choice { .. } => self.choice(shape, cursor, out),
            PropShape::Array(elem, n) => {
                let items = (0..*n).map(|_| self.value(elem, cursor, out)).collect();
                MirExpr::new(ty, MirExprKind::ArrayLit(items))
            }
            PropShape::Slice(elem, max_len) => {
                let len = self.word(*cursor);
                *cursor += 1;
                let items = (0..*max_len).map(|_| self.value(elem, cursor, out)).collect();
                let arr_ty = MirType::Array(Box::new(prop_mir_type(elem)), *max_len);
                let arr_name = self.fresh();
                out.push(MirStmt::Let {
                    name: arr_name.clone(),
                    ty: arr_ty.clone(),
                    value: MirExpr::new(arr_ty.clone(), MirExprKind::ArrayLit(items)),
                });
                let full = MirExpr::new(ty.clone(), MirExprKind::View {
                    op: super::ViewOp::AsSlice,
                    args: vec![prop_local(&arr_name, arr_ty)],
                });
                MirExpr::new(ty, MirExprKind::View {
                    op: super::ViewOp::SubSlice,
                    args: vec![full, prop_int_lit(0, prop_i64()), len],
                })
            }
        }
    }

    // @sace-calls word
    // @sace-calls value
    // @sace-calls fresh
    // @sace-calls prop_local
    // @sace-calls prop_mir_type
    /// A choice: `let t = <zero>`, then `match tag` assigns `t` in the arm of every variant (variant
    /// 0 included), so payload words are only decoded under their own tag: another variant's
    /// payload never reaches a checked narrowing cast of the wrong type.
    fn choice(&mut self, shape: &PropShape, cursor: &mut usize, out: &mut Vec<MirStmt>) -> MirExpr {
        let PropShape::Choice { name, variants } = shape else { return MirExpr::new(MirType::Unit, MirExprKind::Zero) };
        let ty = prop_mir_type(shape);
        let tag_word = *cursor;
        let payload = tag_word + 1;
        *cursor = payload + shape.prop_payload_words();
        let temp = self.fresh();
        out.push(MirStmt::Let { name: temp.clone(), ty: ty.clone(), value: MirExpr::new(ty.clone(), MirExprKind::Zero) });
        let mut arms = Vec::new();
        for v in variants {
            let mut body = Vec::new();
            let mut at = payload;
            let fields = v.fields.iter().map(|(n, s)| (n.clone(), self.value(s, &mut at, &mut body))).collect();
            let value = MirExpr::new(ty.clone(), MirExprKind::Variant { choice: name.clone(), tag: v.tag, fields });
            let place = MirPlace { local: temp.clone(), fields: Vec::new(), ty: ty.clone() };
            body.push(MirStmt::Assign { place, value });
            arms.push(MirArm { pattern: MirPattern::Int(i128::from(v.tag)), body });
        }
        arms.push(MirArm { pattern: MirPattern::Wildcard, body: Vec::new() });
        out.push(MirStmt::Match { scrutinee: self.word(tag_word), arms });
        prop_local(&temp, ty)
    }
}

// @sace-calls prop_shape_of_mir
// @sace-calls prop_word_count
// @sace-calls value
// @sace-calls prop_local
// @sace-calls prop_int_lit
// @sace-calls prop_mir_type
/// The harness function and description of `law`, or why its parameters cannot be generated.
fn prop_law_harness(mir: &MirModule, law: &MirLaw) -> Result<(MirFunction, LawHarness), String> {
    let first = law.ensures.first().ok_or_else(|| "a law needs an `ensures` clause".to_string())?;
    let pred = mir.function(first).ok_or_else(|| format!("predicate `{first}` was not lowered"))?;
    let params = pred
        .params
        .iter()
        .map(|p| Ok((p.name.clone(), PropShape::prop_shape_of_mir(&p.ty, mir).map_err(|r| format!("parameter `{}`: {r}", p.name))?)))
        .collect::<Result<Vec<_>, String>>()?;
    let words = params.iter().fold(0usize, |acc, (_, s)| acc.saturating_add(s.prop_word_count()));
    if words > PROP_MAX_WORDS {
        return Err(format!("parameters need {words} words (at most {PROP_MAX_WORDS} can be generated)"));
    }
    let words_ty = MirType::Array(Box::new(prop_i64()), words.max(1));
    let mut b = HarnessBuilder { words_ty: words_ty.clone(), temps: 0 };
    let (mut body, mut cursor, mut args) = (Vec::new(), 0usize, Vec::new());
    for (i, (_, shape)) in params.iter().enumerate() {
        let value = b.value(shape, &mut cursor, &mut body);
        let (name, ty) = (format!("__sal_p{i}"), prop_mir_type(shape));
        body.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value });
        args.push(prop_local(&name, ty));
    }
    let clauses = law.requires.iter().map(|p| (p, LAW_PROP_DISCARD));
    let ensures = law.ensures.iter().zip(LAW_PROP_FAIL_BASE..);
    for (pred, code) in clauses.chain(ensures) {
        let call_args = args.iter().cloned().map(MirArg::Value).collect();
        let call = MirExpr::new(MirType::Bool, MirExprKind::Call { callee: pred.clone(), args: call_args });
        let cond = MirExpr::new(MirType::Bool, MirExprKind::Unary { op: UnaryOp::Not, operand: Box::new(call) });
        let ret = MirStmt::Return(Some(prop_int_lit(i128::from(code), prop_i64())));
        body.push(MirStmt::If { cond, then_body: vec![ret], else_body: Vec::new() });
    }
    body.push(MirStmt::Return(Some(prop_int_lit(i128::from(LAW_PROP_PASS), prop_i64()))));
    let function = format!("{LAW_PROP_FN_PREFIX}{}", law.name.replace("::", "__"));
    let words_param = MirParam { name: LAW_PROP_WORDS_PARAM.to_string(), ty: words_ty, mode: ParamMode::Read };
    let f = MirFunction {
        name: function.clone(),
        params: vec![words_param],
        ret: prop_i64(),
        pure: false,
        body,
        dec_frame: MirDecFrame::Skip,
        keep_decimals: Vec::new(),
        origin: crate::mir::MirFnOrigin::Synth,
        linkage: crate::mir::MirLinkage::Internal,
    };
    let harness = LawHarness { law: law.name.clone(), function, params, words, ensures: law.ensures.len(), proof: law.proof.clone() };
    Ok((f, harness))
}

// @sace-calls spec_law_predicates
// @sace-calls lower_module_to_mir
// @sace-calls prop_law_harness
// @sace-calls verify_mir
/// Lower every `law` of a checked module into a property-test harness (see the module docs),
/// tree-shaken to the laws' clause predicates and their transitive callees. `test` items are
/// ignored.
///
/// Returns the module and one entry per law in declaration order: [`LawHarnessEntry::Ready`]
/// with the harness function name and parameter shapes, or [`LawHarnessEntry::Unsupported`]
/// when a parameter type cannot be generated (no harness is emitted for it).
///
/// # Errors
/// Returns [`MirError`] if monomorphization, lowering, or verification fails.
// @sace-calls propagate_law_refined_contracts
pub fn lower_law_harnesses_to_mir(module: &Module) -> Result<(MirModule, Vec<LawHarnessEntry>), MirError> {
    let law_module = crate::refined::propagate_law_refined_contracts(module);
    let items = law_module.items.iter().filter(|i| !matches!(i, Item::Test(_))).cloned().collect();
    let (spec_module, laws) = spec_law_predicates(&Module { items }, None);
    if laws.is_empty() {
        return Ok((MirModule::default(), Vec::new()));
    }
    let roots: Vec<&str> = laws.iter().flat_map(|l| l.requires.iter().chain(&l.ensures)).map(String::as_str).collect();
    let mut mir = lower_module_to_mir(&spec_module, Some(&roots))?;
    let mut entries = Vec::with_capacity(laws.len());
    for law in &laws {
        match prop_law_harness(&mir, law) {
            Ok((f, harness)) => {
                mir.functions.push(f);
                entries.push(LawHarnessEntry::Ready(harness));
            }
            Err(reason) => entries.push(LawHarnessEntry::Unsupported { law: law.name.clone(), reason }),
        }
    }
    verify_mir(&mir)?;
    Ok((mir, entries))
}
