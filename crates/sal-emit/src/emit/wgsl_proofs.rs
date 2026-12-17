//! Certified `--proofs` check elision for the WGSL emitter (`sal emit wgsl --proofs`).
//!
//! Consumes the shared `SAL-MIR` proof seam ([`sal_mir::elide`]) with the same fail-closed rules
//! as every backend: facts count only on an exact `FIR` hash match for [`TargetId::Wgsl`] (a
//! `target(wgsl)` override verifies its own target-resolved hash), certificates match the
//! executable `SAL-MIR` site by site, and only `Certified` body facts drop a check. A certified
//! overflow, division, shift / rotate count, cast, or bounds site is printed as the plain WGSL
//! ALU op, and a certified contract `TrapIf` disappears: no `sal_fault` write and no branch,
//! so the shader runs straight-line with zero warp divergence. Every other site keeps its
//! checked `sal_*` helper.
//!
//! WGSL narrows untyped `Int64` / `Float64` literals to 32 bits *after* certification: a
//! certified node whose expression or statement that narrowing changed (its own type or any
//! operand's) loses its certificate, since a fact proved at 64 bits says nothing about 32-bit
//! wraparound.

use super::glsl_syntax::GpuLang;
use super::wgsl_check::{wgsl_precheck, wgsl_reject_zero_arrays};
use super::wgsl_expr::{WgslFn, wgsl_use_helper};
use super::wgsl_narrow::wgsl_narrow_literals;
use super::wgsl_rt::{WgslHelper, WgslScalar};
use super::{TARGET, emit_wgsl_module};
use crate::emit::common::{check_module_ast_aliasing, unsupported};
use crate::emit::mir_common::{MirNode, MirTargetFeatures, gate_mir, lower_for_emit, topo_fn_order, walk_block};
use crate::emit::EmitError;
use sal_core::ast::{BinOp, Module};
use sal_core::numeric::IntWidth;
use sal_core::targets::TargetId;
use sal_mir::elide::{PlainLowering, ProvedNodes, elide_proved_for_target, link_proved};
use sal_mir::facts::ProvedFacts;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirModule, MirStmt, MirType, SiteNode};
use std::collections::{BTreeMap, BTreeSet};

/// WGSL emitted with `--proofs`, plus what was elided (the shape of every emitter's
/// `--proofs` report).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct WgslProvedEmit {
    /// The WGSL source.
    pub code: String,
    /// `"<fn> requires|ensures <i>"` for every dropped contract clause.
    pub elided: Vec<String>,
    /// Why facts were ignored (stale `FIR` hashes, missing functions).
    pub notes: Vec<String>,
    /// One line per function with certified body checks dropped (or why none are).
    pub body: Vec<String>,
    /// Proved-total functions.
    pub total: BTreeSet<String>,
    /// Every emitted function is proved total (no checked arithmetic/bounds/contract traps; `assert` still emits `sal_fault`).
    pub all_total: bool,
}

/// Emit `module` as a WGSL compute library, dropping every runtime check `facts` certify (see
/// the module docs). `allow_smt` (`--elide=smt`) also admits `SmtChecked` facts for contract
/// clauses; body checks always need `Certified` facts. Every function is exported (a WGSL
/// library has no `--entry`), so no `requires` check is ever dropped.
///
/// # Errors
/// [`EmitError::Unsupported`] for any construct outside the WGSL GPU subset.
// @sace-calls wgsl_reject_zero_arrays
// @sace-calls check_module_ast_aliasing
// @sace-calls elide_proved_for_target
// @sace-calls lower_for_emit
// @sace-calls link_proved
// @sace-calls wgsl_proved_shapes
// @sace-calls wgsl_narrow_literals
// @sace-calls wgsl_keep_unnarrowed
// @sace-calls gate_mir
// @sace-calls wgsl_precheck
// @sace-calls topo_fn_order
// @sace-calls all_total
// @sace-calls emit_wgsl_module
pub fn emit_wgsl_with_proofs(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> Result<WgslProvedEmit, EmitError> {
    let module = sal_core::resolve_module_for_target_cow(module, TargetId::Wgsl);
    wgsl_reject_zero_arrays(&module)?;
    check_module_ast_aliasing(&module, TARGET)?;
    let el = elide_proved_for_target(&module, TargetId::Wgsl, facts, None, allow_smt);
    let mut mir = lower_for_emit(&el.module, TARGET)?;
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    let before = wgsl_proved_shapes(&mir, &link.nodes);
    wgsl_narrow_literals(&mut mir);
    let nodes = wgsl_keep_unnarrowed(&mir, &link.nodes, &before);
    gate_mir(&mir, TARGET, &MirTargetFeatures::from_target(TargetId::Wgsl))?;
    wgsl_precheck(&mir)?;
    let order = topo_fn_order(&mir, TARGET)?;
    let dropped = link.nodes.len().saturating_sub(nodes.len());
    let all_total = dropped == 0 && link.all_total(&mir);
    let mut body = link.lines;
    if dropped > 0 {
        body.push(format!("{dropped} certified check(s) kept: WGSL literal narrowing retyped them"));
    }
    let total = if dropped == 0 { link.total } else { BTreeSet::new() };
    let code = emit_wgsl_module(&mir, &order, nodes)?;
    Ok(WgslProvedEmit { code, elided: el.report.elided, notes: el.report.notes, body, total, all_total })
}

/// The node key of statement `s` (`stmt`) or expression `e`.
fn wgsl_site_node(node: MirNode<'_>) -> SiteNode {
    match node {
        MirNode::Stmt(s) => SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true },
        MirNode::Expr(e) => SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false },
    }
}

/// The `Debug` text (own type, operands, and their types) of every certified node of `mir`.
// @sace-calls walk_block
// @sace-calls wgsl_site_node
fn wgsl_proved_shapes(mir: &MirModule, proved: &ProvedNodes) -> BTreeMap<SiteNode, String> {
    let wanted: BTreeSet<SiteNode> = proved.keys().map(|(n, _)| *n).collect();
    let mut out = BTreeMap::new();
    for f in &mir.functions {
        walk_block(&f.body, &mut |node| {
            let key = wgsl_site_node(node);
            if wanted.contains(&key) {
                let text = match node {
                    MirNode::Stmt(s) => format!("{s:?}"),
                    MirNode::Expr(e) => format!("{e:?}"),
                };
                out.insert(key, text);
            }
        });
    }
    out
}

/// `proved` without every node literal narrowing changed (or that `mir` no longer holds).
// @sace-calls wgsl_proved_shapes
fn wgsl_keep_unnarrowed(mir: &MirModule, proved: &ProvedNodes, before: &BTreeMap<SiteNode, String>) -> ProvedNodes {
    let after = wgsl_proved_shapes(mir, proved);
    proved.iter().filter(|((n, _), _)| before.get(n).is_some_and(|b| after.get(n) == Some(b))).map(|(k, v)| (*k, *v)).collect()
}

impl WgslFn<'_, '_> {
    /// `true` when the `kind` check of expression `e` is certified (never in GLSL).
    pub(super) fn proved(&self, e: &MirExpr, kind: SiteKind) -> bool {
        self.module.lang == GpuLang::Wgsl && self.module.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kind))
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    pub(super) fn proved_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.module.lang == GpuLang::Wgsl && self.module.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }
}

/// `true` when every check of integer `op` on `scalar` at `e` is certified: a signed `/` / `%`
/// needs both its zero and its `MIN / -1` check, an unsigned one only the zero check. `f32`
/// division (`sal_div_f32`) is IEEE rounding, never a check.
// @sace-calls proved
pub(super) fn wgsl_arith_proved(f: &WgslFn<'_, '_>, e: &MirExpr, op: BinOp, scalar: WgslScalar) -> bool {
    let signed = scalar == WgslScalar::I32;
    match (scalar, op) {
        (WgslScalar::F32, _) => false,
        (_, BinOp::Add) => f.proved(e, SiteKind::AddOverflow),
        (_, BinOp::Sub) => f.proved(e, SiteKind::SubOverflow),
        (_, BinOp::Mul) => f.proved(e, SiteKind::MulOverflow),
        (_, BinOp::Div) => f.proved(e, SiteKind::DivZero) && (!signed || f.proved(e, SiteKind::DivOverflow)),
        (_, BinOp::Rem) => f.proved(e, SiteKind::RemZero) && (!signed || f.proved(e, SiteKind::RemOverflow)),
        _ => false,
    }
}

/// A shift / rotate count `c` as the `u32` WGSL wants: a plain conversion when certified to
/// lie in `0..32`, else through the faulting `sal_count_*`.
// @sace-calls wgsl_use_helper
pub(super) fn wgsl_count(f: &mut WgslFn<'_, '_>, count_ty: &MirType, c: &str, proved: bool) -> String {
    let unsigned = *count_ty == MirType::Int(IntWidth::UInt32);
    match (proved, unsigned) {
        (true, true) => c.to_string(),
        (true, false) => format!("u32({c})"),
        (false, true) => wgsl_use_helper(f, WgslHelper::CountU32, c),
        (false, false) => wgsl_use_helper(f, WgslHelper::CountI32, c),
    }
}

/// A certified in-bounds array index `raw` of type `ty` as a `u32` slot (`None`: not a 32-bit
/// integer, which the caller rejects).
pub(super) fn wgsl_unchecked_index(ty: &MirType, raw: &str) -> Option<String> {
    match ty {
        MirType::Int(IntWidth::UInt32) => Some(raw.to_string()),
        MirType::Int(IntWidth::Int32) => Some(format!("u32({raw})")),
        _ => None,
    }
}

/// The plain conversion a certified checked cast `helper` of `value` becomes (the checked
/// helper's own success path; `None` for a helper that is not a cast).
pub(super) fn wgsl_unchecked_cast(helper: WgslHelper, value: &str) -> Option<String> {
    match helper {
        WgslHelper::I32ToU32 => Some(format!("u32({value})")),
        WgslHelper::U32ToI32 | WgslHelper::F32ToI32 => Some(format!("i32({value})")),
        WgslHelper::F32ToU32 => Some(format!("u32(trunc({value}))")),
        _ => None,
    }
}
