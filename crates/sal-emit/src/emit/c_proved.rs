//! Certified check elision for the C11 emitter (`sal emit c --proofs <facts>`).
//!
//! Consumes the one shared proof seam ([`sal_mir::elide`]) with the same fail-closed rules as
//! every backend: facts count only for functions whose `FIR` hash, resolved for
//! `TargetId::C11` (a `target(c)` override under its own spec name), matches exactly; certified
//! body sites are matched to this very executable `SAL-MIR` by node address and kind; only
//! `Certified` facts are used unless `--elide=smt`. Every node keeps its checked rendering
//! unless *every* check it carries is certified:
//!
//! * `+ - *` and signed `-x` print as unsigned modular arithmetic cast back (never C signed
//!   overflow UB, even were a certificate wrong), `/ %` as plain C division;
//! * shifts and rotates call an unguarded helper, narrowing and float-to-integer casts are a
//!   plain C conversion, array reads / `arraySet` / standalone `sliceGet` index directly;
//! * a certified `TRAP_CONTRACT` statement is not printed.
//!
//! Checked helpers, `abort()` and `<stdlib.h>` are registered only by the nodes that still
//! need them, so a module whose functions are all proved total carries none of them.

#![forbid(unsafe_code)]

use super::super::common::unsigned_width;
use super::super::{EmitError, EmitProofs, ProvedEmit, unsupported};
use super::c_conv::shift_helper_proved;
use super::c_fn::{FnCx, flush};
use super::c_ops::{TARGET, c_type};
use super::c_runtime::c_width_type;
use super::{CAbi, CEmitOptions, finish_c, lower_c};
use sal_core::ast::{BinOp, Module, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_core::targets::TargetId;
use sal_mir::elide::{PlainLowering, elide_proved_for_target, expr_proved, link_proved, stmt_proved};
use sal_mir::mir::{MirExpr, MirExprKind, MirPlace, MirStmt, MirType, SiteKind, TRAP_CONTRACT, ViewOp};
use std::fmt::Write as _;

// @sace-calls elide_proved_for_target
// @sace-calls lower_c
// @sace-calls link_proved
// @sace-calls finish_c
/// Emit `module` as C11 (or its `--header`) exporting `abi`, dropping every runtime check that
/// `proofs` certify (contract clauses, then body sites of the executable `SAL-MIR`). Every
/// emitted function has external linkage, so `proofs.entries` is ignored: no `requires` is
/// dropped (a C caller may break it).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct C11 cannot soundly lower.
pub fn emit_c_with_proofs(module: &Module, opts: CEmitOptions, abi: CAbi, proofs: &EmitProofs<'_>) -> Result<ProvedEmit, EmitError> {
    let module = sal_core::resolve_module_for_target_cow(module, TargetId::C11);
    let el = elide_proved_for_target(&module, TargetId::C11, proofs.facts, None, proofs.allow_smt);
    let mut mir = lower_c(&el.module)?;
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    let all_total = link.all_total(&mir);
    let code = finish_c(&mir, opts, abi, link.nodes)?;
    Ok(ProvedEmit { code, elided: el.report.elided, notes: el.report.notes, body: link.lines, total: link.total, all_total })
}

// @sace-calls c_width_type
// @sace-calls unsigned_width
/// `l sym r` in the unsigned type of width `w`, cast back to `w`: never C signed-overflow UB,
/// and exactly the checked result whenever that one did not trap.
fn modular(w: IntWidth, sym: &str, l: &str, r: &str) -> String {
    let (t, ut) = (c_width_type(w), c_width_type(unsigned_width(w)));
    let carrier = if w.bit_width() == 128 { ut } else { "uint64_t" };
    format!("(({t})({ut})(({carrier})({ut})({l}) {sym} ({carrier})({ut})({r})))")
}

impl FnCx<'_> {
    // @sace-calls stmt_proved
        // @sace-calls stmt_proved
    // @sace-calls walk_expr
    /// `true` for a certified `TRAP_CONTRACT` statement whose condition is pure and trap-free,
    /// so dropping it never suppresses an unproved trap or side effect.
    pub fn proved_trap(&self, s: &MirStmt) -> bool {
        let MirStmt::TrapIf { cond, code: TRAP_CONTRACT } = s else { return false };
        if !stmt_proved(&self.uses.proved, s, SiteKind::Contract) {
            return false;
        }
        let mut pure = true;
        crate::emit::mir_common::walk_expr(cond, &mut |node| {
            let crate::emit::mir_common::MirNode::Expr(x) = node else { return };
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

    // @sace-calls stmt_proved
    /// `true` for a certified `arraySet` on a 1-D fixed array (stored without its bounds check).
    pub fn proved_store(&self, s: &MirStmt) -> bool {
        let MirStmt::ArraySet { place, .. } = s else { return false };
        matches!(&place.ty, MirType::Array(elem, _) if !matches!(**elem, MirType::Array(..))) && stmt_proved(&self.uses.proved, s, SiteKind::ArrayBounds)
    }

    // @sace-calls seq
    // @sace-calls place_str
    // @sace-calls flush
    /// A certified `arraySet`: index, then value (in order), then a direct store.
    pub fn array_set_proved(&mut self, place: &MirPlace, index: &MirExpr, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        let mut pre = Vec::new();
        let (vals, _, _) = self.seq(&[index, value], &mut pre)?;
        flush(out, &mut pre, pad);
        let _ = writeln!(out, "{pad}{}[{}] = {};", self.place_str(place), vals[0], vals[1]);
        Ok(())
    }

    // @sace-calls seq
    /// Renders two operands left to right (hoisting like [`FnCx::seq`]).
    fn proved_pair(&mut self, a: &MirExpr, b: &MirExpr, pre: &mut Vec<String>) -> Result<(String, String, bool), EmitError> {
        let (vals, _, eff) = self.seq(&[a, b], pre)?;
        match <[String; 2]>::try_from(vals) {
            Ok([x, y]) => Ok((x, y, eff)),
            Err(_) => Err(unsupported(TARGET, "binary operands")),
        }
    }

    // @sace-calls expr_proved
    // @sace-calls proved_pair
    // @sace-calls rv
    // @sace-calls modular
    // @sace-calls shift_helper_proved
    // @sace-calls c_width_type
    // @sace-calls c_type
    /// The unchecked rendering of `e` when every runtime check it carries is certified, else
    /// `None` (nothing rendered: print it checked).
    pub fn proved_rv(&mut self, e: &MirExpr, pre: &mut Vec<String>) -> Result<Option<(String, bool)>, EmitError> {
        use SiteKind::{AddOverflow, ArrayBounds, CastOverflow, DivOverflow, DivZero, MulOverflow, NegOverflow, RemOverflow, RemZero, RotateCount, ShiftCount, SliceBounds, SubOverflow};
        if self.uses.proved.is_empty() {
            return Ok(None);
        }
        Ok(Some(match &e.kind {
            MirExprKind::Binary { op, lhs, rhs } => {
                let MirType::Int(w) = lhs.ty else { return Ok(None) };
                let kinds: &[SiteKind] = match op {
                    BinOp::Add => &[AddOverflow],
                    BinOp::Sub => &[SubOverflow],
                    BinOp::Mul => &[MulOverflow],
                    BinOp::Div if w.is_signed() => &[DivZero, DivOverflow],
                    BinOp::Div => &[DivZero],
                    BinOp::Rem if w.is_signed() => &[RemZero, RemOverflow],
                    BinOp::Rem => &[RemZero],
                    BinOp::Shl | BinOp::Shr => &[ShiftCount],
                    _ => return Ok(None),
                };
                let Some(cw) = rhs.ty.int_width().filter(|_| expr_proved(&self.uses.proved, e, kinds)) else { return Ok(None) };
                let (l, r, eff) = self.proved_pair(lhs, rhs, pre)?;
                let code = match op {
                    BinOp::Add | BinOp::Sub | BinOp::Mul => modular(w, &op.to_string(), &l, &r),
                    BinOp::Div | BinOp::Rem => format!("(({})(({l}) {op} ({r})))", c_width_type(w)),
                    _ => format!("{}({l}, {r})", shift_helper_proved(self.uses, if *op == BinOp::Shl { "shl" } else { "shr" }, w, cw)),
                };
                (code, eff)
            }
            MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
                let MirType::Int(w) = operand.ty else { return Ok(None) };
                if !w.is_signed() || !expr_proved(&self.uses.proved, e, &[NegOverflow]) {
                    return Ok(None);
                }
                let (v, eff) = self.rv(operand, pre)?;
                (modular(w, "-", "0", &v), eff)
            }
            MirExprKind::Cast(inner) => {
                let (MirType::Int(_) | MirType::Float32 | MirType::Float64, MirType::Int(d)) = (&inner.ty, &e.ty) else { return Ok(None) };
                if !expr_proved(&self.uses.proved, e, &[CastOverflow]) {
                    return Ok(None);
                }
                let (v, eff) = self.rv(inner, pre)?;
                (format!("(({})({v}))", c_width_type(*d)), eff)
            }
            MirExprKind::ArrayGet { array, index } => {
                let MirType::Array(elem, _) = &array.ty else { return Ok(None) };
                if matches!(**elem, MirType::Array(..)) || !expr_proved(&self.uses.proved, e, &[ArrayBounds]) {
                    return Ok(None);
                }
                let (a, i, eff) = self.proved_pair(array, index, pre)?;
                (format!("({a}[{i}])"), eff)
            }
            MirExprKind::Rotate { left, value, count } => {
                let (Some(w), Some(cw)) = (value.ty.int_width(), count.ty.int_width()) else { return Ok(None) };
                if !expr_proved(&self.uses.proved, e, &[RotateCount]) {
                    return Ok(None);
                }
                let (v, c, eff) = self.proved_pair(value, count, pre)?;
                (format!("{}({v}, {c})", shift_helper_proved(self.uses, if *left { "rotl" } else { "rotr" }, w, cw)), eff)
            }
            // A standalone C view is `{ const T *base; int64_t len; }` (native views keep the check).
            MirExprKind::View { op: ViewOp::SliceGet, args } if !self.uses.native_header => {
                let ([s, i], MirType::Slice(_)) = (args.as_slice(), args.first().map_or(&MirType::Unit, |a| &a.ty)) else { return Ok(None) };
                if !expr_proved(&self.uses.proved, e, &[SliceBounds]) {
                    return Ok(None);
                }
                c_type(&s.ty, self.uses)?;
                let (sv, iv, eff) = self.proved_pair(s, i, pre)?;
                (format!("(({sv}).base[(int64_t)({iv})])"), eff)
            }
            _ => return Ok(None),
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};

    const SRC: &str = "function addOne(x: Int32) returns Int32\n\
                       requires x >= 0 and x <= 100\n\
                       ensures result >= 1\n\
                       do return x + 1 end\n";

    /// Every site of every function certified under its C11 `FIR` hash (flipped when `stale`).
    fn facts(module: &Module, stale: bool) -> Result<ProvedFacts, String> {
        let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::C11);
        let spec = sal_mir::spec::lower_module_to_spec_mir(&resolved, None).map_err(|e| e.to_string())?;
        let (fir, _) = sal_mir::fir::lower_spec_to_fir_partial(&spec);
        let mut out = ProvedFacts::default();
        for f in &fir.functions {
            let mut fir_hash = fir_fn_hash(&fir, f);
            if stale {
                fir_hash[0] ^= 0xff;
            }
            out.functions.insert(f.name.clone(), FnFacts { fir_hash, elide_sites: f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect() });
        }
        Ok(out)
    }

    #[test]
    fn certified_facts_drop_c_checks_and_stale_facts_fail_closed() -> Result<(), String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let plain = super::super::emit_c_with_abi(&module, CEmitOptions::default(), CAbi::Auto).map_err(|e| e.to_string())?;
        assert!(plain.contains("sal_add_i32(x, "), "{plain}");
        let good = facts(&module, false)?;
        let proofs = EmitProofs { facts: &good, entries: None, allow_smt: false };
        let proved = emit_c_with_proofs(&module, CEmitOptions::default(), CAbi::Auto, &proofs).map_err(|e| e.to_string())?;
        assert_eq!(proved.elided, ["addOne ensures 0"]);
        assert!(!proved.code.contains("sal_add_i32") && proved.body.iter().any(|l| l.starts_with("addOne:")), "{proved:?}");
        // The exported `requires` still traps; `--entry` never drops it in C11.
        let entries = ["addOne"];
        let rooted = EmitProofs { entries: Some(&entries[..]), ..proofs };
        let kept_req = emit_c_with_proofs(&module, CEmitOptions::default(), CAbi::Auto, &rooted).map_err(|e| e.to_string())?;
        assert!(kept_req.code.contains("abort();") && kept_req.code == proved.code, "{}", kept_req.code);
        let old = facts(&module, true)?;
        let stale = emit_c_with_proofs(&module, CEmitOptions::default(), CAbi::Auto, &EmitProofs { facts: &old, ..proofs }).map_err(|e| e.to_string())?;
        assert_eq!(stale.code, plain);
        assert!(stale.elided.is_empty() && stale.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{stale:?}");
        Ok(())
    }
}
