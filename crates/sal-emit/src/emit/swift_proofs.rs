//! Certified check elision for `sal emit swift --proofs`, over the shared `SAL-MIR` proof seam
//! ([`sal_mir::elide`]) with the same fail-closed rules as every backend: facts count only on an
//! exact `FIR` hash match for [`TargetId::Swift`] (a `target(swift)` override verifies its own
//! target-resolved hash), fully proved contract clauses are dropped before lowering, and a body
//! check is elided only at a [`ProvedNodes`] entry of the very `SAL-MIR` printed.
//!
//! A certified site prints its unchecked Swift form instead of the trapping helper:
//! `&+` / `&-` / `&*` for `addingReportingOverflow` closures, `0 &-` for checked negation,
//! `dividedReportingOverflow(by:).partialValue` / `remainderReportingOverflow` for `salDiv` /
//! `salRem` (a plain `/` with a provably non-zero but constant divisor could still be
//! diagnosed by `swiftc`), `&<<` / `&>>` for `salShl` / `salShr`, `salRotBits` for `salRot`,
//! `truncatingIfNeeded` for narrowing integer casts, a direct subscript for `salIdx`, and no
//! statement at all for a certified `TrapIf` whose condition cannot fault itself.

#![forbid(unsafe_code)]

use super::swift_stmt::FnCx;
use super::{TARGET, name_temp_view, print_module};
use crate::emit::common::unsupported;
use crate::emit::mir_common::{MirNode, lower_for_emit, walk_expr};
use crate::emit::{EmitError, EmitProofs, p112_views};
use sal_core::TargetId;
use sal_core::ast::{BinOp, Module, UnaryOp};
use sal_mir::elide::{PlainLowering, elide_proved_for_target, link_proved};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirExprKind, MirStmt, MirType, SiteNode};
use sal_mir::trap::TrapCode;

// @sace-calls check_module_escaping_temp_views
// @sace-calls elide_proved_for_target
// @sace-calls lower_for_emit
// @sace-calls lower_module_to_mir
// @sace-calls name_temp_view
// @sace-calls link_proved
// @sace-calls print_module
/// Emit `module` as Swift 6 source with every check `proofs` certify for `TargetId::Swift`
/// dropped: contract clauses (a `requires` only of a function internal to `proofs.entries`),
/// `f$proved` call sites, and body checks. Fail-closed: stale, forged, SMT-only or misaligned
/// facts leave exactly the output of [`super::emit_swift_from_module`].
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct Swift cannot soundly lower.
pub fn emit_swift_with_proofs(module: &Module, proofs: &EmitProofs<'_>) -> Result<String, EmitError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::Swift);
    p112_views::check_module_escaping_temp_views(&resolved, TARGET)?;
    let el = elide_proved_for_target(&resolved, TargetId::Swift, proofs.facts, proofs.entries, proofs.allow_smt);
    // Lowered exactly like the unproved path (the clones too, through `PlainLowering`); when
    // `--entry` roots are set, non-entry functions take `MirLinkage::Internal` (`private func`).
    let mut mir = lower_for_emit(&el.module, TARGET).map_err(name_temp_view)?;
    if proofs.entries.is_some() {
        mir = sal_mir::mir::lower_module_to_mir(&el.module, proofs.entries).map_err(|e| unsupported(TARGET, e.to_string()))?;
    }
    let link = link_proved(&mut mir, &el, proofs.entries, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    print_module(&mir, &link.nodes)
}

/// `true` when evaluating `e` can never trap (no checked operator, cast, index, view, call or
/// runtime builtin anywhere inside), so a certified check on it may be dropped entirely.
// @sace-calls walk_expr
fn trap_free(e: &MirExpr) -> bool {
    let mut ok = true;
    walk_expr(e, &mut |node| {
        let MirNode::Expr(x) = node else { return };
        ok &= match &x.kind {
            MirExprKind::Binary { op, .. } => !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Shl | BinOp::Shr),
            MirExprKind::Unary { op, .. } => *op != UnaryOp::Neg,
            MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::Zero => true,
            MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::BitCount(..) | MirExprKind::Wrapping { .. } => true,
            _ => false,
        };
    });
    ok
}

impl FnCx<'_> {
    /// `true` when the `kind` check of `node` (an expression, or an `ArraySet` / `TrapIf`
    /// statement) is a certified node of the module being printed.
    pub(super) fn swift_proved(&self, node: MirNode<'_>, kind: SiteKind) -> bool {
        let key = match node {
            MirNode::Stmt(s) => SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true },
            MirNode::Expr(e) => SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false },
        };
        self.proved.contains_key(&(key, kind))
    }

    // @sace-calls swift_proved
    // @sace-calls trap_free
    /// `true` when `s` is a `TrapIf` whose check is certified and whose condition cannot trap.
    pub(super) fn elided_trap(&self, s: &MirStmt) -> bool {
        let MirStmt::TrapIf { cond, code } = s else { return false };
        let kind = TrapCode::from_u8(*code).map_or(SiteKind::Runtime, TrapCode::site_kind);
        self.swift_proved(MirNode::Stmt(s), kind) && trap_free(cond)
    }

    // @sace-calls swift_proved
    /// The unchecked form of integer node `e` (`a op b`, operands already printed) when every
    /// check of `e` is certified, else `None` (the checked helper stays).
    pub(super) fn unchecked_binary(&self, e: &MirExpr, op: BinOp, ty: &MirType, (a, b): (&str, &str)) -> Option<String> {
        let MirType::Int(w) = ty else { return None };
        let signed = w.is_signed();
        let (kinds, text): (&[SiteKind], String) = match op {
            BinOp::Add => (&[SiteKind::AddOverflow], format!("(({a}) &+ ({b}))")),
            BinOp::Sub => (&[SiteKind::SubOverflow], format!("(({a}) &- ({b}))")),
            BinOp::Mul => (&[SiteKind::MulOverflow], format!("(({a}) &* ({b}))")),
            BinOp::Div if signed => (&[SiteKind::DivZero, SiteKind::DivOverflow], format!("({a}).dividedReportingOverflow(by: {b}).partialValue")),
            BinOp::Div => (&[SiteKind::DivZero], format!("({a}).dividedReportingOverflow(by: {b}).partialValue")),
            BinOp::Rem if signed => (&[SiteKind::RemZero, SiteKind::RemOverflow], format!("({a}).remainderReportingOverflow(dividingBy: {b}).partialValue")),
            BinOp::Rem => (&[SiteKind::RemZero], format!("({a}).remainderReportingOverflow(dividingBy: {b}).partialValue")),
            BinOp::Shl => (&[SiteKind::ShiftCount], format!("(({a}) &<< ({b}))")),
            BinOp::Shr => (&[SiteKind::ShiftCount], format!("(({a}) &>> ({b}))")),
            _ => return None,
        };
        kinds.iter().all(|k| self.swift_proved(MirNode::Expr(e), *k)).then_some(text)
    }

    // @sace-calls swift_proved
    /// `(0 &- x)` for a certified signed negation `e`.
    pub(super) fn unchecked_neg(&self, e: &MirExpr, operand: &MirType, x: &str) -> Option<String> {
        let signed = matches!(operand, MirType::Int(w) if w.is_signed());
        (signed && self.swift_proved(MirNode::Expr(e), SiteKind::NegOverflow)).then(|| format!("(0 &- ({x}))"))
    }

    // @sace-calls swift_proved
    /// `T(truncatingIfNeeded: x)` for a certified narrowing integer cast `e`.
    pub(super) fn unchecked_cast(&self, e: &MirExpr, src: &MirType, dst: (&MirType, &str), x: &str) -> Option<String> {
        let ints = matches!((src, dst.0), (MirType::Int(_), MirType::Int(_)));
        (ints && self.swift_proved(MirNode::Expr(e), SiteKind::CastOverflow)).then(|| format!("{}(truncatingIfNeeded: ({x}))", dst.1))
    }
}
