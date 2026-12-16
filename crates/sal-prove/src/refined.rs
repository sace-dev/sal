//! Verification helpers for refined bounded integer types (`UInt24`, `Int24`, `UInt48`, `Port`,
//! and user-defined `type T = Base where <predicate>`).
//!
//! Translates refinement predicates over `self` into:
//! * AST contract expressions (`requires` on parameters, `ensures` on return values);
//! * Tier 0 [`Iv`] intervals (tightened from conjunctions of comparisons over `self`);
//! * `FIR` boolean predicates, [`FirClause`]s, and SMT-LIB2 terms (in [`crate::refined_encode`]).

pub use crate::refined_encode::{
    refined_predicate_to_clause, refined_predicate_to_fir, refined_predicate_to_smt, refined_smt_assumptions,
};

use crate::tier0_iv::Iv;
use sal_core::ast::{BinOp, Expr, Span, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use std::collections::BTreeMap;

const ZERO_SPAN: Span = Span::new(0, 0);

/// Specification of a refined integer type: `type <name> = <base> where <predicate>`.
#[derive(Debug, Clone, PartialEq)]
pub struct RefinedIntSpec {
    pub name: String,
    pub base: IntWidth,
    pub predicate: Expr,
}

impl RefinedIntSpec {
    /// Creates a custom refined integer specification.
    #[must_use]
    pub fn custom(name: impl Into<String>, base: IntWidth, predicate: Expr) -> Self {
        Self { name: name.into(), base, predicate }
    }

    /// Standard `UInt24`: `UInt32 where self <= 0xFFFFFF`.
    // @sace-calls cmp_self
    #[must_use]
    pub fn uint24() -> Self {
        Self::custom("UInt24", IntWidth::UInt32, cmp_self(BinOp::Le, 0x00FF_FFFF))
    }

    /// Standard `Int24`: `Int32 where self >= -8388608 and self <= 8388607`.
    // @sace-calls cmp_self
    // @sace-calls bin_expr
    #[must_use]
    pub fn int24() -> Self {
        let lo = cmp_self(BinOp::Ge, -8_388_608);
        let hi = cmp_self(BinOp::Le, 8_388_607);
        Self::custom("Int24", IntWidth::Int32, bin_expr(BinOp::And, lo, hi))
    }

    /// Standard `UInt48`: `UInt64 where self <= 0xFFFF_FFFF_FFFF`.
    // @sace-calls cmp_self
    #[must_use]
    pub fn uint48() -> Self {
        Self::custom("UInt48", IntWidth::UInt64, cmp_self(BinOp::Le, 0xFFFF_FFFF_FFFF))
    }

    /// Standard `Port`: `UInt16 where self >= 1 and self <= 65535`.
    // @sace-calls cmp_self
    // @sace-calls bin_expr
    #[must_use]
    pub fn port() -> Self {
        let lo = cmp_self(BinOp::Ge, 1);
        let hi = cmp_self(BinOp::Le, 65_535);
        Self::custom("Port", IntWidth::UInt16, bin_expr(BinOp::And, lo, hi))
    }

    /// Canonical registry of standard refined bounded integer types.
    #[must_use]
    pub fn std_builtins() -> BTreeMap<String, Self> {
        let mut map = BTreeMap::new();
        for spec in [Self::uint24(), Self::int24(), Self::uint48(), Self::port()] {
            map.insert(spec.name.clone(), spec);
        }
        map
    }
}

fn int_lit_expr(v: i128) -> Expr {
    if v < 0
        && let Some(pos) = v.checked_neg()
    {
        return Expr::Unary {
            op: UnaryOp::Neg,
            expr: Box::new(Expr::IntLit(pos, ZERO_SPAN)),
            span: ZERO_SPAN,
        };
    }
    Expr::IntLit(v, ZERO_SPAN)
}

fn bin_expr(op: BinOp, lhs: Expr, rhs: Expr) -> Expr {
    Expr::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), span: ZERO_SPAN }
}

// @sace-calls bin_expr
// @sace-calls int_lit_expr
fn cmp_self(op: BinOp, bound: i128) -> Expr {
    bin_expr(op, Expr::Var("self".to_string(), ZERO_SPAN), int_lit_expr(bound))
}

/// Capture-avoiding replacement of every free occurrence of `self` in `expr` with `replacement`.
#[must_use]
pub fn substitute_self(expr: &Expr, replacement: &Expr) -> Expr {
    sal_mir::refined::subst_self(expr, replacement)
}

/// Replaces `self` in `expr` with variable reference `var_name`.
// @sace-calls substitute_self
#[must_use]
pub fn substitute_self_var(expr: &Expr, var_name: &str) -> Expr {
    substitute_self(expr, &Expr::Var(var_name.to_string(), ZERO_SPAN))
}

/// Synthesizes a parameter precondition AST expression (`requires`) from a refined integer type.
// @sace-calls substitute_self_var
#[must_use]
pub fn refined_requires_expr(spec: &RefinedIntSpec, param_name: &str) -> Expr {
    substitute_self_var(&spec.predicate, param_name)
}

/// Synthesizes a return-value postcondition AST expression (`ensures`) from a refined integer type.
// @sace-calls substitute_self_var
#[must_use]
pub fn refined_ensures_expr(spec: &RefinedIntSpec, result_name: &str) -> Expr {
    substitute_self_var(&spec.predicate, result_name)
}

/// Evaluates a constant integer expression (literals, unary negation, checked `+`, `-`, `*`).
#[must_use]
pub fn eval_int_const(expr: &Expr) -> Option<i128> {
    match expr {
        Expr::IntLit(v, _) => Some(*v),
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => eval_int_const(inner)?.checked_neg(),
        Expr::Binary { op: BinOp::Add, lhs, rhs, .. } => eval_int_const(lhs)?.checked_add(eval_int_const(rhs)?),
        Expr::Binary { op: BinOp::Sub, lhs, rhs, .. } => eval_int_const(lhs)?.checked_sub(eval_int_const(rhs)?),
        Expr::Binary { op: BinOp::Mul, lhs, rhs, .. } => eval_int_const(lhs)?.checked_mul(eval_int_const(rhs)?),
        _ => None,
    }
}

/// Extracts the tightest sound Tier 0 [`Iv`] interval implied by `predicate` over `base`.
///
/// Conjunctions of comparisons against `self` tighten `Iv::of_width(base)`; non-interval
/// conjuncts are safely over-approximated. Returns `None` if the extracted bounds are empty.
// @sace-calls tighten_interval
#[must_use]
pub fn extract_refined_interval(predicate: &Expr, base: IntWidth) -> Option<Iv> {
    let mut iv = Iv::of_width(base);
    tighten_interval(predicate, &mut iv)?;
    Some(iv)
}

// @sace-calls eval_int_const
// @sace-calls flip_cmp
fn tighten_interval(expr: &Expr, iv: &mut Iv) -> Option<()> {
    match expr {
        Expr::Binary { op: BinOp::And, lhs, rhs, .. } => {
            tighten_interval(lhs, iv)?;
            tighten_interval(rhs, iv)
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let lhs_self = matches!(lhs.as_ref(), Expr::Var(n, _) if n == "self");
            let rhs_self = matches!(rhs.as_ref(), Expr::Var(n, _) if n == "self");
            let (cmp, bound) = match (lhs_self, eval_int_const(rhs), eval_int_const(lhs), rhs_self) {
                (true, Some(c), _, _) => (*op, c),
                (_, _, Some(c), true) => (flip_cmp(*op)?, c),
                _ => return Some(()),
            };
            let wbound = WideInt::from(bound);
            let narrowed = match cmp {
                BinOp::Eq => Iv::exact(bound),
                BinOp::Ge => Iv { lo: wbound, hi: iv.hi },
                BinOp::Gt => Iv { lo: wbound.checked_add(WideInt::ONE)?, hi: iv.hi },
                BinOp::Le => Iv { lo: iv.lo, hi: wbound },
                BinOp::Lt => Iv { lo: iv.lo, hi: wbound.checked_sub(WideInt::ONE)? },
                _ => return Some(()),
            };
            *iv = iv.meet(narrowed)?;
            Some(())
        }
        Expr::BoolLit(false, _) => None,
        _ => Some(()),
    }
}

const fn flip_cmp(op: BinOp) -> Option<BinOp> {
    match op {
        BinOp::Eq => Some(BinOp::Eq),
        BinOp::Ne => Some(BinOp::Ne),
        BinOp::Lt => Some(BinOp::Gt),
        BinOp::Le => Some(BinOp::Ge),
        BinOp::Gt => Some(BinOp::Lt),
        BinOp::Ge => Some(BinOp::Le),
        _ => None,
    }
}
