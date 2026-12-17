//! `FIR` and SMT-LIB2 encoding for refined bounded-integer predicates.
//!
//! Companion to [`crate::refined`]: lowers refinement predicates over `self` to total
//! `FIR` boolean expressions ([`FirExpr`] / [`FirClause`]) and directly to SMT-LIB2 terms
//! under any [`Dialect`] (`BvDialect` or `LiaDialect`).

use crate::refined::{RefinedIntSpec, eval_int_const};
use crate::smt::flatten::smt_and;
use crate::smt::{Dialect, EncodeError, EncoderBugs, Leaf, LeafSort};
use sal_core::ast::{BinOp, Expr, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirBind, FirClause, FirCmp, FirExpr, FirLit, FirPrim, FirType, FirVar, SiteId};

const fn binop_to_fir_cmp(op: BinOp) -> Option<FirCmp> {
    match op {
        BinOp::Eq => Some(FirCmp::Eq),
        BinOp::Ne => Some(FirCmp::Ne),
        BinOp::Lt => Some(FirCmp::Lt),
        BinOp::Le => Some(FirCmp::Le),
        BinOp::Gt => Some(FirCmp::Gt),
        BinOp::Ge => Some(FirCmp::Ge),
        _ => None,
    }
}

const fn binop_to_fir_prim(op: BinOp, base: IntWidth) -> Option<FirPrim> {
    match op {
        BinOp::Add => Some(FirPrim::Add(base)),
        BinOp::Sub => Some(FirPrim::Sub(base)),
        BinOp::Mul => Some(FirPrim::Mul(base)),
        BinOp::Div => Some(FirPrim::Div(base)),
        BinOp::Rem => Some(FirPrim::Rem(base)),
        BinOp::BitAnd => Some(FirPrim::BitAnd(base)),
        BinOp::BitOr => Some(FirPrim::BitOr(base)),
        BinOp::BitXor => Some(FirPrim::BitXor(base)),
        BinOp::Shl => Some(FirPrim::Shl(base)),
        BinOp::Shr => Some(FirPrim::Shr(base)),
        _ => None,
    }
}

/// Lowers a bounded-integer refinement predicate AST into a total `FIR` boolean expression.
///
/// # Errors
/// Returns an error if `predicate` contains an unsupported construct, a non-boolean top-level
/// expression, or an integer literal outside `base`'s representable range.
// @sace-calls lower_fir_expr
pub fn refined_predicate_to_fir(predicate: &Expr, self_var: FirVar, base: IntWidth) -> Result<FirExpr, String> {
    let (expr, is_bool) = lower_fir_expr(predicate, self_var, base)?;
    if !is_bool {
        return Err("refinement predicate must have Bool type".to_string());
    }
    Ok(expr)
}

/// Builds a [`FirClause`] enforcing or assuming `spec` on `var`.
///
/// # Errors
/// Returns an error if `spec.predicate` cannot be lowered to `FIR`.
// @sace-calls refined_predicate_to_fir
pub fn refined_predicate_to_clause(
    index: u32,
    spec: &RefinedIntSpec,
    var: FirVar,
    param_hint: &str,
    site: Option<SiteId>,
) -> Result<FirClause, String> {
    let body = refined_predicate_to_fir(&spec.predicate, var, spec.base)?;
    Ok(FirClause {
        index,
        site,
        params: vec![FirBind { var, ty: FirType::Int(spec.base), hint: param_hint.to_string() }],
        body,
    })
}

// @sace-calls eval_int_const
// @sace-calls lower_fir_bin
fn lower_fir_expr(expr: &Expr, self_var: FirVar, base: IntWidth) -> Result<(FirExpr, bool), String> {
    match expr {
        Expr::Var(name, _) if name == "self" => Ok((FirExpr::Var(self_var), false)),
        Expr::BoolLit(b, _) => Ok((FirExpr::Lit(FirLit::Bool(*b)), true)),
        Expr::IntLit(v, _) => {
            if !base.in_range(*v) {
                return Err(format!("literal {v} out of range for {}", base.type_name()));
            }
            Ok((FirExpr::Lit(FirLit::Int(*v, base)), false))
        }
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            if let Some(v) = eval_int_const(expr) {
                if !base.in_range(v) {
                    return Err(format!("literal {v} out of range for {}", base.type_name()));
                }
                return Ok((FirExpr::Lit(FirLit::Int(v, base)), false));
            }
            let (a, is_bool) = lower_fir_expr(inner, self_var, base)?;
            if is_bool {
                return Err("cannot negate Bool in refinement predicate".to_string());
            }
            Ok((FirExpr::Prim { op: FirPrim::Neg(base), args: vec![a] }, false))
        }
        Expr::Unary { op: UnaryOp::Not, expr: inner, .. } => {
            let (a, is_bool) = lower_fir_expr(inner, self_var, base)?;
            if !is_bool {
                return Err("`not` expects Bool in refinement predicate".to_string());
            }
            Ok((FirExpr::Prim { op: FirPrim::Not, args: vec![a] }, true))
        }
        Expr::Unary { op: UnaryOp::BitNot, expr: inner, .. } => {
            let (a, is_bool) = lower_fir_expr(inner, self_var, base)?;
            if is_bool {
                return Err("`~` expects integer in refinement predicate".to_string());
            }
            Ok((FirExpr::Prim { op: FirPrim::BitNot(base), args: vec![a] }, false))
        }
        Expr::Binary { op, lhs, rhs, .. } => lower_fir_bin(*op, lhs, rhs, self_var, base),
        other => Err(format!("unsupported refinement predicate expression: {other:?}")),
    }
}

// @sace-calls lower_fir_expr
// @sace-calls binop_to_fir_cmp
// @sace-calls binop_to_fir_prim
fn lower_fir_bin(op: BinOp, lhs: &Expr, rhs: &Expr, self_var: FirVar, base: IntWidth) -> Result<(FirExpr, bool), String> {
    let (l, l_bool) = lower_fir_expr(lhs, self_var, base)?;
    let (r, r_bool) = lower_fir_expr(rhs, self_var, base)?;
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies => {
            if !l_bool || !r_bool {
                return Err(format!("`{op}` expects Bool operands"));
            }
            let ite = match op {
                BinOp::And => FirExpr::Ite { cond: Box::new(l), then_e: Box::new(r), else_e: Box::new(FirExpr::Lit(FirLit::Bool(false))) },
                BinOp::Or => FirExpr::Ite { cond: Box::new(l), then_e: Box::new(FirExpr::Lit(FirLit::Bool(true))), else_e: Box::new(r) },
                _ => FirExpr::Ite { cond: Box::new(l), then_e: Box::new(r), else_e: Box::new(FirExpr::Lit(FirLit::Bool(true))) },
            };
            Ok((ite, true))
        }
        _ => {
            if let Some(cmp) = binop_to_fir_cmp(op) {
                if l_bool != r_bool {
                    return Err("cannot compare Bool with integer".to_string());
                }
                let width = (!l_bool).then_some(base);
                return Ok((FirExpr::Prim { op: FirPrim::Cmp(cmp, width), args: vec![l, r] }, true));
            }
            if l_bool || r_bool {
                return Err(format!("operator `{op}` expects integer operands"));
            }
            let prim = binop_to_fir_prim(op, base).ok_or_else(|| format!("unsupported refinement operator `{op}`"))?;
            Ok((FirExpr::Prim { op: prim, args: vec![l, r] }, false))
        }
    }
}

/// Encodes a bounded-integer refinement predicate directly to an SMT-LIB2 boolean term
/// over `term` under `dialect` (`BvDialect` or `LiaDialect`).
///
/// # Errors
/// Returns an [`EncodeError`] if `predicate` uses an operation unsupported by `dialect` or
/// is not boolean-typed.
// @sace-calls encode_smt_expr
pub fn refined_predicate_to_smt(
    predicate: &Expr,
    term: &str,
    base: IntWidth,
    dialect: &dyn Dialect,
) -> Result<String, EncodeError> {
    let leaf = encode_smt_expr(predicate, term, base, dialect)?;
    if leaf.sort != LeafSort::Bool {
        return Err("refinement predicate must encode to Bool".to_string());
    }
    Ok(leaf.term)
}

/// Builds SMT-LIB2 boolean assumption terms for every refined parameter in `params`.
///
/// # Errors
/// Returns an [`EncodeError`] if any parameter's predicate cannot be encoded under `dialect`.
// @sace-calls refined_predicate_to_smt
pub fn refined_smt_assumptions(
    params: &[(String, &RefinedIntSpec)],
    dialect: &dyn Dialect,
) -> Result<Vec<String>, EncodeError> {
    let mut out = Vec::with_capacity(params.len());
    for (term, spec) in params {
        out.push(refined_predicate_to_smt(&spec.predicate, term, spec.base, dialect)?);
    }
    Ok(out)
}

// @sace-calls eval_int_const
// @sace-calls encode_smt_bin
fn encode_smt_expr(expr: &Expr, self_term: &str, base: IntWidth, d: &dyn Dialect) -> Result<Leaf, EncodeError> {
    let bugs = EncoderBugs::default();
    match expr {
        Expr::Var(name, _) if name == "self" => Ok(Leaf { term: self_term.to_string(), sort: LeafSort::Int(base) }),
        Expr::BoolLit(b, _) => Ok(Leaf { term: if *b { "true" } else { "false" }.to_string(), sort: LeafSort::Bool }),
        Expr::IntLit(v, _) => {
            if !base.in_range(*v) {
                return Err(format!("literal {v} out of range for {}", base.type_name()));
            }
            Ok(Leaf { term: d.lit(*v, base), sort: LeafSort::Int(base) })
        }
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            if let Some(v) = eval_int_const(expr) {
                if !base.in_range(v) {
                    return Err(format!("literal {v} out of range for {}", base.type_name()));
                }
                return Ok(Leaf { term: d.lit(v, base), sort: LeafSort::Int(base) });
            }
            let a = encode_smt_expr(inner, self_term, base, d)?;
            let t = d.prim(FirPrim::Neg(base), &[a], bugs)?;
            Ok(Leaf { term: t, sort: LeafSort::Int(base) })
        }
        Expr::Unary { op: UnaryOp::Not, expr: inner, .. } => {
            let a = encode_smt_expr(inner, self_term, base, d)?;
            let t = d.prim(FirPrim::Not, &[a], bugs)?;
            Ok(Leaf { term: t, sort: LeafSort::Bool })
        }
        Expr::Unary { op: UnaryOp::BitNot, expr: inner, .. } => {
            let a = encode_smt_expr(inner, self_term, base, d)?;
            let t = d.prim(FirPrim::BitNot(base), &[a], bugs)?;
            Ok(Leaf { term: t, sort: LeafSort::Int(base) })
        }
        Expr::Binary { op, lhs, rhs, .. } => encode_smt_bin(*op, lhs, rhs, self_term, base, d),
        other => Err(format!("unsupported refinement predicate expression: {other:?}")),
    }
}

// @sace-calls encode_smt_expr
// @sace-calls binop_to_fir_cmp
// @sace-calls binop_to_fir_prim
// @sace-calls smt_and
fn encode_smt_bin(
    op: BinOp,
    lhs: &Expr,
    rhs: &Expr,
    self_term: &str,
    base: IntWidth,
    d: &dyn Dialect,
) -> Result<Leaf, EncodeError> {
    let l = encode_smt_expr(lhs, self_term, base, d)?;
    let r = encode_smt_expr(rhs, self_term, base, d)?;
    let bugs = EncoderBugs::default();
    match op {
        BinOp::And => Ok(Leaf { term: smt_and(&[l.term, r.term]), sort: LeafSort::Bool }),
        BinOp::Or => {
            let t = match (l.term.as_str(), r.term.as_str()) {
                ("true", _) | (_, "true") => "true".to_string(),
                ("false", _) => r.term,
                (_, "false") => l.term,
                _ => format!("(or {} {})", l.term, r.term),
            };
            Ok(Leaf { term: t, sort: LeafSort::Bool })
        }
        BinOp::Implies => Ok(Leaf { term: format!("(=> {} {})", l.term, r.term), sort: LeafSort::Bool }),
        _ => {
            if let Some(cmp) = binop_to_fir_cmp(op) {
                let width = match l.sort {
                    LeafSort::Int(w) => Some(w),
                    LeafSort::Bool => None,
                    LeafSort::Arr(_) | LeafSort::Dec => return Err("cannot compare arrays or decimals in refinement".to_string()),
                };
                let t = d.prim(FirPrim::Cmp(cmp, width), &[l, r], bugs)?;
                return Ok(Leaf { term: t, sort: LeafSort::Bool });
            }
            let prim = binop_to_fir_prim(op, base).ok_or_else(|| format!("unsupported refinement operator `{op}`"))?;
            let t = d.prim(prim, &[l, r], bugs)?;
            Ok(Leaf { term: t, sort: LeafSort::Int(base) })
        }
    }
}
