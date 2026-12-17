#![forbid(unsafe_code)]
//! Backend-neutral lowering plans, export/linkage policies, layout walkers, and shared
//! constants for Cranelift (JIT/AOT), LLVM IR, and WebAssembly 1.0.

pub(crate) mod entry;
pub(crate) mod linkage;
pub(crate) mod own_eq;

use sal_core::ast::BinOp;
use sal_mir::mir::{MirError, MirExpr, MirExprKind, MirModule, MirType};

/// 64-bit FNV-1a offset basis used by `sal_rt_hash_init` and the WASM inline hash emitter.
pub(crate) const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;

/// 64-bit FNV-1a prime used by `sal_rt_hash_mix` and the WASM inline hash emitter.
pub(crate) const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

/// SplitMix64 golden-ratio increment folded into each hashed word.
pub(crate) const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

/// `(right_shift, multiplier)` stages of the SplitMix64 finalizer (followed by `^ (z >> 31)`).
pub(crate) const SPLITMIX_STEPS: [(i64, u64); 2] = [
    (30, 0xbf58_476d_1ce4_e5b9),
    (27, 0x94d0_49bb_1331_11eb),
];

/// The single literal or local every slot of `elems` repeats, when `elems.len() >= min_len`
/// so a counted fill loop beats unrolled stores.
#[must_use]
pub(crate) fn uniform_fill_slot(elems: &[MirExpr], min_len: usize) -> Option<&MirExpr> {
    let (first, rest) = elems.split_first()?;
    let atom = matches!(
        first.kind,
        MirExprKind::Int(_)
            | MirExprKind::Float(_)
            | MirExprKind::Bool(_)
            | MirExprKind::Zero
            | MirExprKind::Local(_)
    );
    (atom && elems.len() >= min_len && rest.iter().all(|e| e == first)).then_some(first)
}

/// Canonical runtime lowering of a `Decimal128` binary operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DecimalBinOp {
    /// Trapping arithmetic returning a `Decimal` handle (must check sticky runtime error).
    Arith(&'static str),
    /// Direct boolean runtime predicate (`0` / `1`), no error check.
    DirectBool(&'static str),
    /// Negated `sal_rt_dec_eq` (`eq == 0`).
    NotEq,
    /// Ordered comparison through `sal_rt_dec_cmp` (`-1`, `0`, `1`).
    Cmp(DecimalCmp),
}

/// Ordered predicate applied to the `-1 / 0 / 1` result of `sal_rt_dec_cmp`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DecimalCmp {
    Le,
    Gt,
    Ge,
}

/// Classify a `Decimal128` binary operator into its runtime call plan.
#[must_use]
pub(crate) const fn decimal_binop_plan(op: BinOp) -> Option<DecimalBinOp> {
    Some(match op {
        BinOp::Add => DecimalBinOp::Arith("sal_rt_dec_add"),
        BinOp::Sub => DecimalBinOp::Arith("sal_rt_dec_sub"),
        BinOp::Mul => DecimalBinOp::Arith("sal_rt_dec_mul"),
        BinOp::Eq => DecimalBinOp::DirectBool("sal_rt_dec_eq"),
        BinOp::Lt => DecimalBinOp::DirectBool("sal_rt_dec_lt"),
        BinOp::Ne => DecimalBinOp::NotEq,
        BinOp::Le => DecimalBinOp::Cmp(DecimalCmp::Le),
        BinOp::Gt => DecimalBinOp::Cmp(DecimalCmp::Gt),
        BinOp::Ge => DecimalBinOp::Cmp(DecimalCmp::Ge),
        _ => return None,
    })
}

/// Unpack a `MirError` into `Ok((function_or_scope, message))` or `Err(missing_entry_name)`.
pub(crate) fn mir_error_parts(e: MirError, layout_scope: &str) -> Result<(String, String), String> {
    match e {
        MirError::Lower { function, message } => Ok((function, message)),
        MirError::Verify { scope, message } => Ok((scope, message)),
        MirError::Layout(message) => Ok((layout_scope.to_string(), message)),
        MirError::EntryNotFound(name) => Err(name),
        MirError::EntryAmbiguous { .. } => Ok(("<entry>".to_string(), e.to_string())),
    }
}

/// One step of a recursive layout walk relative to the current aggregate base address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum WalkStep {
    /// A leaf handle slot at `offset` bytes from the current base (`offset / 8` word index).
    Slot { offset: u32 },
    /// A choice at `offset` bytes from the current base whose tag selects active variant steps
    /// (offsets inside each arm remain relative to the current base).
    Choice { offset: u32, tag_ty: MirType, arms: Vec<(i64, Vec<WalkStep>)> },
    /// `len` contiguous elements of `stride` bytes starting at `offset` from the current base;
    /// `elem` steps are relative to each element's start (`0`).
    Array { offset: u32, len: usize, stride: u32, elem: Vec<WalkStep> },
}

fn collect_walk_steps(
    mir: &MirModule,
    ty: &MirType,
    base: u32,
    is_leaf: &impl Fn(&MirType) -> bool,
    contains: &impl Fn(&MirType) -> bool,
    out: &mut Vec<WalkStep>,
) {
    if is_leaf(ty) {
        out.push(WalkStep::Slot { offset: base });
        return;
    }
    match ty {
        MirType::Record(name) => {
            for f in mir.records.get(name).into_iter().flat_map(|r| &r.fields) {
                if contains(&f.ty) {
                    collect_walk_steps(mir, &f.ty, base + f.offset, is_leaf, contains, out);
                }
            }
        }
        MirType::Choice(name) => {
            let mut arms = Vec::new();
            for v in mir.choices.get(name).into_iter().flat_map(|c| &c.variants) {
                let mut body = Vec::new();
                for f in v.fields.iter().filter(|f| contains(&f.ty)) {
                    collect_walk_steps(mir, &f.ty, base + f.offset, is_leaf, contains, &mut body);
                }
                if !body.is_empty() {
                    arms.push((v.tag, body));
                }
            }
            if !arms.is_empty() {
                out.push(WalkStep::Choice { offset: base, tag_ty: ty.clone(), arms });
            }
        }
        MirType::Array(elem, len) if *len > 0 && contains(elem) => {
            let mut elem_steps = Vec::new();
            collect_walk_steps(mir, elem, 0, is_leaf, contains, &mut elem_steps);
            if !elem_steps.is_empty() {
                out.push(WalkStep::Array {
                    offset: base,
                    len: *len,
                    stride: mir.size_of(elem),
                    elem: elem_steps,
                });
            }
        }
        _ => {}
    }
}

// @sace-calls collect_walk_steps
/// Ordered handle-walk steps for every `Decimal128` slot inside a value of `ty`.
#[must_use]
pub(crate) fn walk_decimal_slots(mir: &MirModule, ty: &MirType) -> Vec<WalkStep> {
    let mut steps = Vec::new();
    collect_walk_steps(
        mir,
        ty,
        0,
        &|t| matches!(t, MirType::Decimal),
        &|t| mir.contains_decimal(t),
        &mut steps,
    );
    steps
}

// @sace-calls collect_walk_steps
/// Ordered handle-walk steps for every inline `Own<T>` slot inside a value of `ty`.
#[must_use]
pub(crate) fn walk_own_slots(mir: &MirModule, ty: &MirType) -> Vec<WalkStep> {
    let mut steps = Vec::new();
    collect_walk_steps(
        mir,
        ty,
        0,
        &|t| matches!(t, MirType::Own(_)),
        &|t| mir.needs_drop(t),
        &mut steps,
    );
    steps
}
