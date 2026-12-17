//! `sal emit js --proofs`: certified check elision for the ES2022 emitter over the one shared
//! proof seam ([`sal_mir::elide`]).
//!
//! [`emit_js_with_proofs`] drops every fully proved contract clause before `SAL-MIR` lowering, links
//! the body certificates against the very executable `SAL-MIR` it prints ([`link_proved`]), and
//! renders each certified node without its runtime guard: integer `+ - * / %` and negation as
//! exact `BigInt` operators (the value is proved in range, so no `salChk`), shifts and rotates
//! without the count check, narrowing casts without `salCastInt` / `salFloatToInt`, array and
//! `Slice` element access without `salIndex`, and certified `Contract` traps not at all. Every
//! value keeps its exact `BigInt` representation. Fail-closed: a stale `FIR` hash, an unaligned
//! body, an `SmtChecked` fact without `allow_smt`, or an unproved sibling site keeps the check.
//! `requires`-free `f$proved` clones are internal and never exported to the host.

#![forbid(unsafe_code)]

use super::super::EmitError;
use super::super::common::unsupported;
use super::super::mir_common::lower_for_emit;
use super::super::p112_views::check_module_escaping_temp_views;
use super::js_expr::{expr, owned, place};
use super::js_runtime::TARGET;
use super::emit_lowered;
use sal_core::TargetId;
use sal_core::ast::{BinOp, Module, UnaryOp};
use sal_mir::elide::{PlainLowering, ProvedNodes, elide_proved_for_target, link_proved};
use sal_mir::facts::ProvedFacts;
use sal_mir::mir::{MirExpr, MirExprKind, MirModule, MirStmt, MirType, SiteKind, SiteNode, TRAP_CONTRACT, ViewOp};
use std::collections::BTreeSet;
use std::ops::Deref;

/// ES2022 emitted with `--proofs`, plus what was elided (the shape of every emitter's
/// `--proofs` report).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct JsProvedEmit {
    /// The ES2022 module source.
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

/// Guard-free runtime used only by certified nodes (appended when any node is certified).
pub(super) const JS_PROVED_RT: &str = "function salRotRaw(a, c, bits, signed, left) {
  const b = BigInt(bits), u = BigInt.asUintN(bits, a);
  const r = left ? (u << c) | (u >> ((b - c) % b)) : (u >> c) | (u << ((b - c) % b));
  return salWrap(r, bits, signed);
}
function salSliceAt(s, i) { return s.b[s.o + Number(i)]; }
function salSliceSetAt(s, i, v) { s.b[s.o + Number(i)] = v; }
function salSubSliceAt(s, lo, hi) { const l = Number(lo); return { b: s.b, o: s.o + l, n: Number(hi) - l }; }
";

/// The module being printed and its certified nodes (empty without `--proofs`).
pub(super) struct JsCx<'m> {
    m: &'m MirModule,
    proved: &'m ProvedNodes,
}

impl<'m> JsCx<'m> {
    pub(super) const fn new(m: &'m MirModule, proved: &'m ProvedNodes) -> Self {
        Self { m, proved }
    }

    /// `true` when every check in `kinds` of expression `e` is certified.
    fn certified(&self, e: &MirExpr, kinds: &[SiteKind]) -> bool {
        let node = SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false };
        kinds.iter().all(|k| self.proved.contains_key(&(node, *k)))
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    fn certified_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }
}

impl Deref for JsCx<'_> {
    type Target = MirModule;

    fn deref(&self) -> &MirModule {
        self.m
    }
}

/// The checks of integer binary `op` (signedness `signed`) and its guard-free `BigInt` operator.
fn int_binary_checks(op: BinOp, signed: bool) -> Option<(&'static [SiteKind], &'static str)> {
    Some(match (op, signed) {
        (BinOp::Add, _) => (&[SiteKind::AddOverflow], "+"),
        (BinOp::Sub, _) => (&[SiteKind::SubOverflow], "-"),
        (BinOp::Mul, _) => (&[SiteKind::MulOverflow], "*"),
        (BinOp::Div, true) => (&[SiteKind::DivZero, SiteKind::DivOverflow], "/"),
        (BinOp::Div, false) => (&[SiteKind::DivZero], "/"),
        (BinOp::Rem, true) => (&[SiteKind::RemZero, SiteKind::RemOverflow], "%"),
        (BinOp::Rem, false) => (&[SiteKind::RemZero], "%"),
        (BinOp::Shl, _) => (&[SiteKind::ShiftCount], "<<"),
        (BinOp::Shr, _) => (&[SiteKind::ShiftCount], ">>"),
        _ => return None,
    })
}

// @sace-calls int_binary_checks
// @sace-calls certified
// @sace-calls expr
/// `e` rendered without its runtime guard when every check of `e` is certified (`None`: print
/// it checked). Operands render in the same left-to-right order as the checked form.
pub(super) fn js_proved_expr(e: &MirExpr, cx: &JsCx<'_>) -> Result<Option<String>, EmitError> {
    if cx.proved.is_empty() {
        return Ok(None);
    }
    let w = e.ty.int_width();
    Ok(Some(match (&e.kind, w) {
        (MirExprKind::Binary { op, lhs, rhs }, Some(w)) => {
            let Some((_, sym)) = int_binary_checks(*op, w.is_signed()).filter(|(k, _)| cx.certified(e, k)) else { return Ok(None) };
            let (l, r) = (expr(lhs, cx)?, expr(rhs, cx)?);
            if *op == BinOp::Shl {
                format!("salWrap(({l}) << ({r}), {}, {})", w.bit_width(), w.is_signed())
            } else {
                format!("(({l}) {sym} ({r}))")
            }
        }
        (MirExprKind::Unary { op: UnaryOp::Neg, operand }, Some(_)) if cx.certified(e, &[SiteKind::NegOverflow]) => format!("(-({}))", expr(operand, cx)?),
        (MirExprKind::Cast(inner), Some(_)) if cx.certified(e, &[SiteKind::CastOverflow]) => match inner.ty {
            MirType::Int(_) => expr(inner, cx)?,
            MirType::Float32 | MirType::Float64 => format!("BigInt(Math.trunc({}))", expr(inner, cx)?),
            _ => return Ok(None),
        },
        (MirExprKind::Rotate { left, value, count }, Some(w)) if cx.certified(e, &[SiteKind::RotateCount]) => {
            format!("salRotRaw({}, {}, {}, {}, {left})", expr(value, cx)?, expr(count, cx)?, w.bit_width(), w.is_signed())
        }
        (MirExprKind::ArrayGet { array, index }, _) if matches!(array.ty, MirType::Array(..)) && cx.certified(e, &[SiteKind::ArrayBounds]) => {
            format!("{}[Number({})]", expr(array, cx)?, expr(index, cx)?)
        }
        (MirExprKind::View { op: ViewOp::SliceGet, args }, _) if cx.certified(e, &[SiteKind::SliceBounds]) => match args.as_slice() {
            [s, i] => format!("salSliceAt({}, {})", expr(s, cx)?, expr(i, cx)?),
            _ => return Ok(None),
        },
        (MirExprKind::View { op: ViewOp::SubSlice, args }, _) if cx.certified(e, &[SiteKind::SliceBounds]) => match args.as_slice() {
            [s, lo, hi] => format!("salTagSlice(salSubSliceAt({}, {}, {}))", expr(s, cx)?, expr(lo, cx)?, expr(hi, cx)?),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    }))
}

// @sace-calls certified_stmt
// @sace-calls place
// @sace-calls expr
// @sace-calls owned
/// Statement `s` without its certified check (`Some("")`: a certified `Contract` trap, dropped;
/// `None`: print it checked).
pub(super) fn js_proved_stmt(s: &MirStmt, cx: &JsCx<'_>) -> Result<Option<String>, EmitError> {
    if cx.proved.is_empty() {
        return Ok(None);
    }
    Ok(Some(match s {
        MirStmt::TrapIf { code: TRAP_CONTRACT, .. } if cx.certified_stmt(s, SiteKind::Contract) => String::new(),
        MirStmt::ArraySet { place: p, index, value } => match p.ty {
            MirType::Slice(_) if cx.certified_stmt(s, SiteKind::SliceBounds) => format!("salSliceSetAt({}, {}, {});", place(p), expr(index, cx)?, owned(value, cx)?),
            MirType::Array(..) if cx.certified_stmt(s, SiteKind::ArrayBounds) => format!("{}[Number({})] = {};", place(p), expr(index, cx)?, owned(value, cx)?),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    }))
}

// @sace-calls elide_proved_for_target
// @sace-calls check_module_escaping_temp_views
// @sace-calls lower_for_emit
// @sace-calls link_proved
// @sace-calls emit_lowered
/// `sal emit js --proofs`: `module` as an ES2022 module with every runtime check `facts` certify
/// elided (see the module docs). `allow_smt` (`--elide=smt`) also admits `SmtChecked` facts for
/// contract clauses; body checks always need `Certified` facts. Every function is a host export
/// (no `--entry` roots), so no `requires` clause is dropped and no `f$proved` clone is made.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct ES2022 cannot soundly lower.
pub fn emit_js_with_proofs(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> Result<JsProvedEmit, EmitError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::Js);
    let el = elide_proved_for_target(&resolved, TargetId::Js, facts, None, allow_smt);
    check_module_escaping_temp_views(&el.module, TARGET)?;
    let mut mir = lower_for_emit(&el.module, TARGET)?;
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    let code = emit_lowered(&mir, &link.nodes)?;
    let all_total = link.all_total(&mir);
    Ok(JsProvedEmit { code, elided: el.report.elided, notes: el.report.notes, body: link.lines, total: link.total, all_total })
}
