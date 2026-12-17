//! `Decimal` in `FIR` 3.1: SAL's exact `Decimal128` (a mantissa of at most 34 digits and a
//! `scale <= 28`, see `proofs/SAL/Numeric/Decimal.lean` and the native runtime) as one exact
//! fixed-point integer.
//!
//! Every `Decimal128` is `v / 10^28` for an integer `v` (its scale is at most 28) and every
//! runtime result is normalized, so a value is fully described by `v`: `==` / `<` compare `v`,
//! `+`, `-` and unary `-` are exact on `v`, and `a * b` is `v_a * v_b / 10^28`. A result is a
//! `Decimal128` exactly when it has a normal form with at most 34 digits and scale at most 28:
//! [`FirPrim::DecAddOk`] / [`FirPrim::DecSubOk`] / [`FirPrim::DecMulOk`] sit under the
//! `AddOverflow` / `SubOverflow` / `MulOverflow` check of the operator's site (the runtime
//! raises `Overflow` for both a too-long coefficient and a scale above 28). Negation never
//! faults (the coefficient range is symmetric), so its `NegOverflow` site checks `true`.
//! `SAL-MIR` already rejects `Decimal` `/` and `%`; `Decimal`-to-integer casts, 128-bit
//! integer sources and the `decimal*` runtime builtins stay unsupported (fail closed).

use super::expr::{Builder, Env};
use super::lower::{FnCx, unsupported};
use super::{FirCmp, FirError, FirExpr, FirLit, FirPrim, FirType};
use crate::mir::sites::{SiteKind, site_addr};
use crate::mir::{MirExpr, MirType};
use sal_core::ast::BinOp;
use sal_core::numeric::Decimal128;

/// The fixed-point scale of a `FIR` `Decimal`: `v = value * 10^DEC_FIXED_SCALE`.
pub const DEC_FIXED_SCALE: u8 = 28;

/// The exact fixed-point integer `mantissa * 10^(28 - scale)` as decimal text (`None` for a
/// scale above 28, which no `Decimal128` has).
#[must_use]
pub fn dec_fixed_text(mantissa: i128, scale: u8) -> Option<String> {
    let zeros = usize::from(DEC_FIXED_SCALE.checked_sub(scale)?);
    if mantissa == 0 {
        return Some("0".to_string());
    }
    let sign = if mantissa < 0 { "-" } else { "" };
    Some(format!("{sign}{}{}", mantissa.unsigned_abs(), "0".repeat(zeros)))
}

/// The `Decimal128` whose fixed-point integer is `text` (an optional `-`, then digits), or
/// `None` when that value is not a `Decimal128` (more than 34 significant digits).
#[must_use]
pub fn dec_from_fixed_text(text: &str) -> Option<Decimal128> {
    let (neg, digits) = text.strip_prefix('-').map_or((false, text), |d| (true, d));
    if digits.is_empty() || !digits.bytes().all(|c| c.is_ascii_digit()) {
        return None;
    }
    let digits = digits.trim_start_matches('0');
    if digits.is_empty() {
        return Some(Decimal128::from_int(0));
    }
    let cut = digits.len() - digits.trim_end_matches('0').len();
    let shift = cut.min(usize::from(DEC_FIXED_SCALE));
    let int_digits = digits.get(..digits.len() - shift)?;
    let scale = DEC_FIXED_SCALE - u8::try_from(shift).ok()?;
    if int_digits.len() > 34 {
        return None;
    }
    let mantissa: i128 = int_digits.parse().ok()?;
    Decimal128::from_scaled(if neg { -mantissa } else { mantissa }, scale).ok().map(Decimal128::normalize)
}

fn dec_prim(op: FirPrim, args: Vec<FirExpr>) -> FirExpr {
    FirExpr::Prim { op, args }
}

impl FnCx<'_> {
    // @sace-calls unsupported
    /// A `Decimal` literal (the runtime's own parser, then the normal form).
    pub(super) fn fir_dec_lit(&self, text: &str) -> Result<FirExpr, FirError> {
        let d = Decimal128::parse_str(text).map_err(|e| unsupported(&self.fn_name, format!("`Decimal` literal `{text}` ({e:?})")))?.normalize();
        Ok(FirExpr::Lit(FirLit::Dec(d.mantissa(), d.scale())))
    }

    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls site_addr
    /// Unary `-` on a `Decimal` (total; its `NegOverflow` site checks `true`).
    pub(super) fn fir_dec_neg(&mut self, e: &MirExpr, v: FirExpr, b: &mut Builder) -> Result<FirExpr, FirError> {
        let v = b.atom(self, v, FirType::Decimal, "$neg");
        self.fir_check(b, site_addr(e), SiteKind::NegOverflow, 0, FirExpr::Lit(FirLit::Bool(true)))?;
        Ok(dec_prim(FirPrim::DecNeg, vec![v]))
    }

    // @sace-calls unsupported
    /// An integer-to-`Decimal` cast (exact and total for every width up to 64 bits).
    pub(super) fn fir_dec_cast(&self, inner: &MirExpr, v: FirExpr) -> Result<FirExpr, FirError> {
        match &inner.ty {
            MirType::Int(w) if w.bit_width() <= 64 => Ok(dec_prim(FirPrim::DecFromInt(*w), vec![v])),
            other => Err(unsupported(&self.fn_name, format!("a cast from {other:?} to `Decimal`"))),
        }
    }

    // @sace-calls fir_lower_expr
    // @sace-calls fir_check
    // @sace-calls atom
    // @sace-calls site_addr
    // @sace-calls unsupported
    /// `Decimal` comparisons and checked `+`, `-`, `*` (operands bound in evaluation order).
    pub(super) fn fir_dec_binary(&mut self, e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        if rhs.ty != MirType::Decimal {
            return Err(unsupported(&self.fn_name, format!("binary `{op}` on `Decimal` and {:?}", rhs.ty)));
        }
        let l = self.fir_lower_expr(lhs, b, env)?;
        let r = self.fir_lower_expr(rhs, b, env)?;
        let cmp = match op {
            BinOp::Eq => Some(FirCmp::Eq),
            BinOp::Ne => Some(FirCmp::Ne),
            BinOp::Lt => Some(FirCmp::Lt),
            BinOp::Le => Some(FirCmp::Le),
            BinOp::Gt => Some(FirCmp::Gt),
            BinOp::Ge => Some(FirCmp::Ge),
            _ => None,
        };
        if let Some(c) = cmp {
            return Ok(dec_prim(FirPrim::DecCmp(c), vec![l, r]));
        }
        let (kind, ok, result) = match op {
            BinOp::Add => (SiteKind::AddOverflow, FirPrim::DecAddOk, FirPrim::DecAdd),
            BinOp::Sub => (SiteKind::SubOverflow, FirPrim::DecSubOk, FirPrim::DecSub),
            BinOp::Mul => (SiteKind::MulOverflow, FirPrim::DecMulOk, FirPrim::DecMul),
            other => return Err(unsupported(&self.fn_name, format!("binary `{other}` on `Decimal`"))),
        };
        let l = b.atom(self, l, FirType::Decimal, "$lhs");
        let r = b.atom(self, r, FirType::Decimal, "$rhs");
        self.fir_check(b, site_addr(e), kind, 0, dec_prim(ok, vec![l.clone(), r.clone()]))?;
        Ok(dec_prim(result, vec![l, r]))
    }
}

#[cfg(test)]
mod tests {
    use super::{dec_fixed_text, dec_from_fixed_text};
    use sal_core::numeric::Decimal128;

    #[test]
    fn fixed_point_text_round_trips_normal_forms() {
        assert_eq!(dec_fixed_text(25, 3).as_deref(), Some("250000000000000000000000000"));
        assert_eq!(dec_fixed_text(-3, 1).as_deref(), Some("-3000000000000000000000000000"));
        assert_eq!(dec_fixed_text(0, 7).as_deref(), Some("0"));
        assert_eq!(dec_fixed_text(1, 29), None);
        for (m, s) in [(25_i128, 3_u8), (-3, 1), (1, 28), (9_999_999_999_999_999_999_999_999_999_999_999, 0), (7, 0)] {
            let text = dec_fixed_text(m, s).unwrap_or_default();
            assert_eq!(dec_from_fixed_text(&text), Decimal128::from_scaled(m, s).ok(), "{text}");
        }
        assert_eq!(dec_from_fixed_text(&format!("1{}", "0".repeat(61))).map(Decimal128::scale), Some(0), "10^33 at scale 0");
        assert_eq!(dec_from_fixed_text(&format!("1{}", "0".repeat(62))), None, "35 digits");
        assert_eq!(dec_from_fixed_text("12x"), None);
        assert_eq!(dec_from_fixed_text("-0"), Some(Decimal128::from_int(0)));
    }
}
