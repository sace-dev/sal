//! `sal emit rust --proofs`: certified check elision over the shared [`sal_mir::elide`] seam.
//!
//! The module is contract-elided for `TargetId::Rust`, lowered to executable `SAL-MIR` and
//! linked ([`link_proved`]) against exactly the `SAL-MIR` this emitter prints, so a certified
//! site is found by its node address. A certified site prints the unchecked spelling
//! (`wrapping_*`, a plain `as` cast, a direct index, no `sal_trap` guard); every other site keeps
//! its trapping `sal_*` helper, which is then registered only when some site still uses it.
//!
//! Fail-closed: stale or forged facts (any `FIR` hash mismatch) certify nothing, an operator
//! with two checks (`DivZero` + `DivOverflow`) drops them only when both are certified,
//! `SmtChecked` facts count only with `allow_smt`, and with `--entry` roots every other
//! function (each `f$proved` clone included) is a private `fn`, so a dropped `requires` is never
//! reachable from outside the emitted crate.

use super::rust_expr::RsCx;
use super::rust_ops::TARGET;
use super::rust_runtime::rs_int_info;
use super::super::mir_common::{MirNode, lower_for_emit, walk_expr};
use super::super::{EmitError, EmitProofs, unsupported};
use sal_core::ast::{BinOp, Module, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_core::targets::TargetId;
use sal_mir::elide::{PlainLowering, elide_proved_for_target, link_proved};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirExprKind, MirStmt, MirType, SiteNode, ViewOp, lower_module_to_mir};
use sal_mir::trap::TrapCode;
use std::collections::BTreeSet;

/// Rust emitted with `--proofs`, plus what was elided (the shape of `WgslProvedEmit`).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct RustProvedEmit {
    /// The Rust source.
    pub code: String,
    /// `"<fn> requires|ensures <i>"` for every dropped contract clause.
    pub elided: Vec<String>,
    /// Why facts were ignored (stale `FIR` hashes, missing functions).
    pub notes: Vec<String>,
    /// One line per function with certified body checks dropped (or why none are).
    pub body: Vec<String>,
    /// Proved-total functions.
    pub total: BTreeSet<String>,
    /// Every emitted function is proved total.
    pub all_total: bool,
}

// @sace-calls elide_proved_for_target
// @sace-calls lower_for_emit
// @sace-calls lower_module_to_mir
// @sace-calls link_proved
// @sace-calls emit_lowered
// @sace-calls check_module_escaping_temp_views
// @sace-calls check_module_ast_aliasing
/// Emit `module` as Rust with every check `proofs` certify elided (see the module docs).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct Rust cannot soundly lower.
pub fn emit_rust_with_proofs(module: &Module, proofs: &EmitProofs<'_>) -> Result<RustProvedEmit, EmitError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::Rust);
    super::check_module_escaping_temp_views(&resolved, TARGET)?;
    super::check_module_ast_aliasing(&resolved, TARGET)?;
    let el = elide_proved_for_target(&resolved, TargetId::Rust, proofs.facts, proofs.entries, proofs.allow_smt);
    // `lower_for_emit` applies the emitter gates; `--entry` roots then fix the linkage.
    let mut mir = lower_for_emit(&el.module, TARGET)?;
    if proofs.entries.is_some() {
        mir = lower_module_to_mir(&el.module, proofs.entries).map_err(|e| unsupported(TARGET, e.to_string()))?;
    }
    let link = link_proved(&mut mir, &el, proofs.entries, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    // `mir` is printed in place: the certified addresses are identities of this very value.
    let code = super::emit_lowered(&mir, Some(&link.nodes))?;
    let all_total = link.all_total(&mir);
    Ok(RustProvedEmit { code, elided: el.report.elided, notes: el.report.notes, body: link.lines, total: link.total, all_total })
}

impl RsCx<'_> {
    /// `true` when the `kind` check of expression `e` is certified.
    pub fn proved(&self, e: &MirExpr, kind: SiteKind) -> bool {
        let node = SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false };
        self.proofs.is_some_and(|p| p.contains_key(&(node, kind)))
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    pub fn proved_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        let node = SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true };
        self.proofs.is_some_and(|p| p.contains_key(&(node, kind)))
    }

    // @sace-calls proved_stmt
        // @sace-calls proved_stmt
    // @sace-calls walk_expr
    /// `true` when the `TrapIf` statement `s` with trap `code` is certified never to fire and its
    /// condition is pure and trap-free, so dropping it cannot suppress an unproved trap or effect.
    pub fn proved_trap(&self, s: &MirStmt, code: u8) -> bool {
        let MirStmt::TrapIf { cond, .. } = s else { return false };
        if !self.proved_stmt(s, TrapCode::from_u8(code).map_or(SiteKind::Runtime, TrapCode::site_kind)) {
            return false;
        }
        let mut pure = true;
        walk_expr(cond, &mut |node| {
            let MirNode::Expr(x) = node else { return };
            pure &= match &x.kind {
                MirExprKind::Binary { op, .. } => !matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr
                ),
                MirExprKind::Unary { op, .. } => *op != UnaryOp::Neg,
                MirExprKind::Int(_)
                | MirExprKind::Float(_)
                | MirExprKind::Bool(_)
                | MirExprKind::Str(_)
                | MirExprKind::Zero
                | MirExprKind::Local(_)
                | MirExprKind::Field { .. }
                | MirExprKind::BitCount(..)
                | MirExprKind::Wrapping { .. } => true,
                _ => false,
            };
        });
        pure
    }

    /// `true` when every one of `kinds` is certified on `e` (and there is at least one).
    fn proved_all(&self, e: &MirExpr, kinds: &[SiteKind]) -> bool {
        !kinds.is_empty() && kinds.iter().all(|k| self.proved(e, *k))
    }
}

// @sace-calls proved_all
/// The unchecked spelling of the certified integer operator `e` (`l op r` of width `w`), or
/// `None` when any of its checks is unproved.
pub fn rs_proved_binary(cx: &RsCx<'_>, e: &MirExpr, op: BinOp, w: IntWidth, l: &str, r: &str) -> Option<String> {
    let (kinds, method): (&[SiteKind], &str) = match (op, w.is_signed()) {
        (BinOp::Add, _) => (&[SiteKind::AddOverflow], "wrapping_add"),
        (BinOp::Sub, _) => (&[SiteKind::SubOverflow], "wrapping_sub"),
        (BinOp::Mul, _) => (&[SiteKind::MulOverflow], "wrapping_mul"),
        (BinOp::Div, true) => (&[SiteKind::DivZero, SiteKind::DivOverflow], "wrapping_div"),
        (BinOp::Div, false) => (&[SiteKind::DivZero], "wrapping_div"),
        (BinOp::Rem, true) => (&[SiteKind::RemZero, SiteKind::RemOverflow], "wrapping_rem"),
        (BinOp::Rem, false) => (&[SiteKind::RemZero], "wrapping_rem"),
        (BinOp::Shl, _) => return cx.proved(e, SiteKind::ShiftCount).then(|| format!("({l}).wrapping_shl(({r}) as u32)")),
        (BinOp::Shr, _) => return cx.proved(e, SiteKind::ShiftCount).then(|| format!("({l}).wrapping_shr(({r}) as u32)")),
        _ => return None,
    };
    cx.proved_all(e, kinds).then(|| format!("({l}).{method}({r})"))
}

/// `-x` for a certified signed negation.
pub fn rs_proved_neg(cx: &RsCx<'_>, e: &MirExpr, x: &str) -> Option<String> {
    cx.proved(e, SiteKind::NegOverflow).then(|| format!("({x}).wrapping_neg()"))
}

/// `rotate_left` / `rotate_right` with a certified in-range count.
pub fn rs_proved_rotate(cx: &RsCx<'_>, e: &MirExpr, left: bool, v: &str, c: &str) -> Option<String> {
    let method = if left { "rotate_left" } else { "rotate_right" };
    cx.proved(e, SiteKind::RotateCount).then(|| format!("({v}).{method}(({c}) as u32)"))
}

// @sace-calls rs_int_info
/// A certified narrowing integer or float-to-integer cast as a plain (then exact) `as`.
pub fn rs_proved_cast(cx: &RsCx<'_>, e: &MirExpr, src: &MirType, inner: &str) -> Option<String> {
    let MirType::Int(dst) = e.ty else { return None };
    let castable = matches!(src, MirType::Int(_) | MirType::Float32 | MirType::Float64);
    (castable && cx.proved(e, SiteKind::CastOverflow)).then(|| format!("(({inner}) as {})", rs_int_info(dst).0))
}

/// A certified read-only `sliceGet` / `subSlice` as a direct index / range (`ops`: the view,
/// then its integer operands).
pub fn rs_proved_view(cx: &RsCx<'_>, e: &MirExpr, op: ViewOp, ops: &[String]) -> Option<String> {
    if !cx.proved(e, SiteKind::SliceBounds) {
        return None;
    }
    match (op, ops) {
        (ViewOp::SliceGet, [s, i]) => Some(format!("(({s})[({i}) as usize]).clone()")),
        (ViewOp::SubSlice, [s, lo, hi]) => Some(format!("&({s})[(({lo}) as usize)..(({hi}) as usize)]")),
        _ => None,
    }
}
