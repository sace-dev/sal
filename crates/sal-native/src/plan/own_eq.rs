//! Same-slot fast path for copy-on-write `Own<T>` equality (Wave 3A).
//!
//! `let b = a` on an `Own<T>` is an `O(1)` alias of the same box, so the structural
//! `__sal_eq_Own_*` helper would otherwise walk two identical trees node by node. When `==` on
//! `T` is reflexive, a box always equals itself: the helper first asks the runtime whether both
//! handles name the same live box (`sal_rt_own_same`) and answers `true` without reading the
//! payload. `Float32` / `Float64` (`NaN != NaN`) and `Decimal` anywhere inside `T` keep the full
//! walk, as do opaque handles and containers, so the rewrite never changes an answer; it never
//! allocates, retains or releases (the helpers take `read` parameters and bind no locals before
//! the guard), so it is observationally pure.
//!
//! Native-only: the Cranelift JIT / AOT and LLVM pipelines run it after `verify_mir_native`
//! (see `jit::driver::native_mir`), WebAssembly in `wasm::prepare_mir`; source emitters never
//! see the runtime call.

use sal_core::ast::{BinOp, ParamMode};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirExpr, MirExprKind, MirFnOrigin, MirFunction, MirModule, MirParam, MirStmt, MirType};
use std::collections::BTreeSet;

/// Runtime builtin: `1` when two `Own` handles are live aliases of the same box, else `0`.
pub(crate) const OWN_SAME: &str = "sal_rt_own_same";

/// Prefix of the synthesized structural equality helpers (`mono::derive`).
const EQ_PREFIX: &str = "__sal_eq_";

// @sace-calls own_eq_payload
// @sace-calls prepend_same_slot
// @sace-calls reflexive
/// Prepend the same-slot fast path to every synthesized `Own<T>` equality helper whose `T`
/// compares reflexively (idempotent).
pub(crate) fn short_circuit_own_eq(mir: &mut MirModule) {
    let targets: Vec<usize> = mir
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| own_eq_payload(f).is_some_and(|inner| reflexive(mir, inner, &mut BTreeSet::new())))
        .map(|(i, _)| i)
        .collect();
    for i in targets {
        if let Some(f) = mir.functions.get_mut(i) {
            prepend_same_slot(f);
        }
    }
}

/// `T` of a synthesized `__sal_eq_*(read a: Own<T>, read b: Own<T>) returns Bool` helper (a
/// `take` / `edit` parameter would make the early `return true` skip its release or write-back,
/// so only borrowed operands qualify).
fn own_eq_payload(f: &MirFunction) -> Option<&MirType> {
    if f.origin != MirFnOrigin::Synth || !f.name.starts_with(EQ_PREFIX) || f.ret != MirType::Bool {
        return None;
    }
    match f.params.as_slice() {
        [a, b] if a.ty == b.ty && a.mode == ParamMode::Read && b.mode == ParamMode::Read => match &a.ty {
            MirType::Own(inner) => Some(inner),
            _ => None,
        },
        _ => None,
    }
}

/// `x == x` holds for every value of `ty` (no float, decimal, handle or container inside;
/// recursive records / choices are assumed reflexive while being visited).
fn reflexive(mir: &MirModule, ty: &MirType, seen: &mut BTreeSet<String>) -> bool {
    match ty {
        MirType::Int(_) | MirType::Bool | MirType::String | MirType::Bytes | MirType::Unit => true,
        MirType::Own(inner) | MirType::Array(inner, _) => reflexive(mir, inner, seen),
        MirType::Record(name) => {
            !seen.insert(name.clone())
                || mir.records.get(name).is_some_and(|r| r.fields.iter().all(|f| reflexive(mir, &f.ty, seen)))
        }
        MirType::Choice(name) => {
            !seen.insert(name.clone())
                || mir.choices.get(name).is_some_and(|c| {
                    c.variants.iter().all(|v| v.fields.iter().all(|f| reflexive(mir, &f.ty, seen)))
                })
        }
        MirType::Float32
        | MirType::Float64
        | MirType::Decimal
        | MirType::Handle
        | MirType::Container(..)
        | MirType::Slice(_)
        | MirType::StrSlice => false,
    }
}

/// `if sal_rt_own_same(a, b) != 0 then return true end` ahead of the structural walk.
fn prepend_same_slot(f: &mut MirFunction) {
    let [a, b] = f.params.as_slice() else {
        return;
    };
    let word = MirType::Int(IntWidth::Int64);
    let handle = |p: &MirParam| MirExpr::new(p.ty.clone(), MirExprKind::Local(p.name.clone()));
    let args = vec![handle(a), handle(b)];
    let same = MirExpr::new(word.clone(), MirExprKind::Runtime { symbol: OWN_SAME.into(), args, check_error: false });
    let zero = MirExpr::new(word, MirExprKind::Int(0));
    let cond = MirExpr::new(MirType::Bool, MirExprKind::Binary { op: BinOp::Ne, lhs: Box::new(same), rhs: Box::new(zero) });
    let fast = MirStmt::If {
        cond,
        then_body: vec![MirStmt::Return(Some(MirExpr::new(MirType::Bool, MirExprKind::Bool(true))))],
        else_body: Vec::new(),
    };
    if f.body.first() != Some(&fast) {
        f.body.insert(0, fast);
    }
}
