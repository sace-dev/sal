//! Kotlin certified check elision (`sal emit kotlin --proofs`). A checked integer operator,
//! signed negation, shift / rotate count, narrowing cast or fixed-array index whose obligation
//! site [`sal_mir::elide::link_proved`] certified in this very `SAL-MIR` is printed as the
//! direct Kotlin operation instead of its throwing `sal*` runtime helper, and a certified
//! `TrapIf` (a dropped `Contract` check) is not printed at all.
//!
//! Fail-closed: a node goes direct only when *every* site kind it carries is certified (a
//! signed `/` needs both `DivZero` and `DivOverflow`); lookups are by node address in the MIR
//! being printed (a sibling node never inherits a certificate); `Decimal`, `Int128` / `UInt128`
//! and `Slice` view sites always keep their checks.

#![forbid(unsafe_code)]

use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirExprKind, MirStmt, MirType, SiteNode};
use sal_mir::trap::TrapCode;
use crate::emit::mir_common::{MirNode, walk_expr};
use super::kotlin_expr::kt_to_method;
use super::kotlin_stmt::FnCx;

impl FnCx<'_> {
    /// `true` when the `kind` check of expression `e` is certified.
    pub fn kt_proved(&self, e: &MirExpr, kind: SiteKind) -> bool {
        self.proved_nodes.contains_key(&(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kind))
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    pub fn kt_proved_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.proved_nodes.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }

    // @sace-calls kt_proved
    /// `true` when `kinds` is non-empty and every one of them is certified on `e`.
    fn kt_proved_all(&self, e: &MirExpr, kinds: &[SiteKind]) -> bool {
        !kinds.is_empty() && kinds.iter().all(|k| self.kt_proved(e, *k))
    }
}

/// Widths a direct Kotlin operator computes exactly (`Int128` / `UInt128` are not native).
const fn native_width(w: IntWidth) -> bool {
    !matches!(w, IntWidth::Int128 | IntWidth::UInt128)
}

// @sace-calls kt_to_method
/// Kotlin promotes 8/16-bit operands to `Int` / `UInt`: narrow the (proved in-range) result back.
fn narrow(v: String, w: IntWidth) -> String {
    match w {
        IntWidth::Int8 | IntWidth::Int16 | IntWidth::UInt8 | IntWidth::UInt16 => format!("{v}.{}()", kt_to_method(w)),
        _ => v,
    }
}

/// The Kotlin token of a checked integer `op` on `w` and the site kinds its node carries, in
/// the order `SAL-MIR` numbers them.
fn arith_kinds(op: BinOp, w: IntWidth) -> Option<(&'static str, Vec<SiteKind>)> {
    let signed = w.is_signed();
    Some(match op {
        BinOp::Add => ("+", vec![SiteKind::AddOverflow]),
        BinOp::Sub => ("-", vec![SiteKind::SubOverflow]),
        BinOp::Mul => ("*", vec![SiteKind::MulOverflow]),
        BinOp::Div if signed => ("/", vec![SiteKind::DivZero, SiteKind::DivOverflow]),
        BinOp::Div => ("/", vec![SiteKind::DivZero]),
        BinOp::Rem if signed => ("%", vec![SiteKind::RemZero, SiteKind::RemOverflow]),
        BinOp::Rem => ("%", vec![SiteKind::RemZero]),
        _ => return None,
    })
}

// @sace-calls arith_kinds
// @sace-calls native_width
// @sace-calls kt_proved_all
// @sace-calls narrow
/// Direct `a op b` for the integer arithmetic node `e` when all its sites are certified.
pub fn direct_arith(e: &MirExpr, op: BinOp, w: IntWidth, (a, b): (&str, &str), cx: &FnCx<'_>) -> Option<String> {
    let (tok, kinds) = arith_kinds(op, w)?;
    (native_width(w) && cx.kt_proved_all(e, &kinds)).then(|| narrow(format!("(({a}) {tok} ({b}))"), w))
}

// @sace-calls native_width
// @sace-calls kt_proved
// @sace-calls narrow
/// Unchecked `-x` for the signed negation node `e` when its `NegOverflow` site is certified.
pub fn direct_neg(e: &MirExpr, w: IntWidth, x: &str, cx: &FnCx<'_>) -> Option<String> {
    (w.is_signed() && native_width(w) && cx.kt_proved(e, SiteKind::NegOverflow)).then(|| narrow(format!("(-({x}))"), w))
}

// @sace-calls native_width
// @sace-calls kt_proved
// @sace-calls kt_to_method
/// Direct `shl` / `shr` / `ushr` on the `Long` widening when the `ShiftCount` site is certified.
pub fn direct_shift(e: &MirExpr, op: BinOp, w: IntWidth, (a, b): (&str, &str), cx: &FnCx<'_>) -> Option<String> {
    let tok = match op {
        BinOp::Shl => "shl",
        BinOp::Shr if w.is_signed() => "shr",
        BinOp::Shr => "ushr",
        _ => return None,
    };
    (native_width(w) && cx.kt_proved(e, SiteKind::ShiftCount)).then(|| format!("(({a}).toLong() {tok} ({b}).toInt()).{}()", kt_to_method(w)))
}

// @sace-calls native_width
// @sace-calls kt_proved
// @sace-calls kt_to_method
/// `salRotRaw` (no count check) when the `RotateCount` site of `e` is certified.
pub fn direct_rotate(e: &MirExpr, left: bool, w: IntWidth, (v, n): (&str, &str), cx: &FnCx<'_>) -> Option<String> {
    (native_width(w) && cx.kt_proved(e, SiteKind::RotateCount))
        .then(|| format!("salRotRaw(({v}).toLong(), ({n}).toInt(), {}, {left}).{}()", w.bit_width(), kt_to_method(w)))
}

// @sace-calls native_width
// @sace-calls kt_proved
// @sace-calls kt_to_method
/// Plain `toX()` conversion of the narrowing cast `e` when its `CastOverflow` site is certified.
pub fn direct_cast(e: &MirExpr, src: &MirType, dw: IntWidth, x: &str, cx: &FnCx<'_>) -> Option<String> {
    if !native_width(dw) || !cx.kt_proved(e, SiteKind::CastOverflow) {
        return None;
    }
    match src {
        MirType::Int(sw) if native_width(*sw) => Some(format!("({x}).{}()", kt_to_method(dw))),
        MirType::Float32 | MirType::Float64 if dw == IntWidth::UInt64 => Some(format!("({x}).toDouble().toULong()")),
        MirType::Float32 | MirType::Float64 => Some(format!("({x}).toDouble().toLong().{}()", kt_to_method(dw))),
        _ => None,
    }
}

// @sace-calls kt_proved
/// The raw `Int` index of the `ArrayGet` node `e` when its `ArrayBounds` site is certified.
pub fn direct_index(e: &MirExpr, idx: &str, cx: &FnCx<'_>) -> Option<String> {
    cx.kt_proved(e, SiteKind::ArrayBounds).then(|| format!("({idx}).toInt()"))
}

// @sace-calls kt_proved_stmt
/// The raw `Int` index of the `ArraySet` statement `s` when its `ArrayBounds` site is certified.
pub fn direct_index_stmt(s: &MirStmt, idx: &str, cx: &FnCx<'_>) -> Option<String> {
    cx.kt_proved_stmt(s, SiteKind::ArrayBounds).then(|| format!("({idx}).toInt()"))
}

// @sace-calls kt_proved_stmt
// @sace-calls walk_expr
// @sace-calls from_u8
// @sace-calls site_kind
/// `true` when the `TrapIf` statement `s` (trap `code`) is a certified check whose condition is
/// pure and trap-free, so the whole statement can be dropped without hiding a trap or effect.
pub fn trap_elided(s: &MirStmt, code: u8, cx: &FnCx<'_>) -> bool {
    let MirStmt::TrapIf { cond, .. } = s else { return false };
    if !TrapCode::from_u8(code).is_some_and(|t| cx.kt_proved_stmt(s, t.site_kind())) {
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
