//! Refined bounded integer type aliases (`type UInt24 = UInt32 where self <= 0xFFFFFF`):
//! declaration validation, alias chain peeling, constant predicate evaluation, and
//! compile-time bounds checking at alias boundaries.

use super::const_eval::{ConstInt, fold_const_int};
use super::{Diagnostic, FnChecker, MAX_CHECK_DEPTH, SymbolTable, check_fn, diag, table};
use crate::ast::{
    BinOp, ContractClause, EffectSet, Expr, FnDecl, FnSig, Param, ParamMode, Span, TypeAliasDecl,
    TypeExpr, UnaryOp, Visibility,
};
use crate::numeric::IntWidth;
use crate::parser::format_expr;
use std::collections::BTreeSet;

impl SymbolTable {
    /// Follows `type` alias chains to their underlying non-alias base type (cycle-safe).
    #[must_use]
    pub fn peel_type_aliases<'a>(&'a self, ty: &'a TypeExpr) -> &'a TypeExpr {
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        while let TypeExpr::Named(n) = cur
            && seen.insert(n.as_str())
            && let Some(alias) = self.type_aliases.get(n)
        {
            cur = &alias.base;
        }
        cur
    }

    /// Underlying integer scalar width of `ty`, peeling any `type` alias chain.
    #[must_use]
    pub fn alias_base_width(&self, ty: &TypeExpr) -> Option<IntWidth> {
        match self.peel_type_aliases(ty) {
            TypeExpr::Named(name) => IntWidth::from_type_name(name),
            _ => None,
        }
    }

    /// True when `ty` directly names a declared `type` alias.
    #[must_use]
    pub fn is_refined_alias(&self, ty: &TypeExpr) -> bool {
        matches!(ty, TypeExpr::Named(n) if self.type_aliases.contains_key(n))
    }

    /// All `(alias_name, predicate)` pairs along the `type` alias chain of `ty`,
    /// ordered from base-most alias to outermost alias (cycle-safe).
    #[must_use]
    pub fn alias_predicates<'a>(&'a self, ty: &'a TypeExpr) -> Vec<(&'a str, &'a Expr)> {
        let mut chain = Vec::new();
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        while let TypeExpr::Named(n) = cur
            && seen.insert(n.as_str())
            && let Some(alias) = self.type_aliases.get(n)
        {
            if let Some(pred) = &alias.predicate {
                chain.push((alias.name.as_str(), pred));
            }
            cur = &alias.base;
        }
        chain.reverse();
        chain
    }
}

/// Returns true if `alias_name`'s base chain loops back onto itself or hits a cycle.
fn has_alias_cycle(alias_name: &str, base: &TypeExpr, table: &SymbolTable) -> bool {
    let mut seen = BTreeSet::new();
    seen.insert(alias_name);
    let mut cur = base;
    while let TypeExpr::Named(n) = cur {
        if !seen.insert(n.as_str()) {
            return true;
        }
        let Some(next) = table.type_aliases.get(n) else {
            break;
        };
        cur = &next.base;
    }
    false
}

/// Validates a `type Name = Base [where pred]` declaration:
/// - `base` must be a valid, non-cyclic integer scalar type (or alias of one);
/// - `predicate` (if present) must typecheck as a pure `Bool` specification over `self: base`.
// @sace-calls has_alias_cycle
// @sace-calls check_fn
pub(super) fn check_type_alias_decl(
    alias: &TypeAliasDecl,
    table: &SymbolTable,
    diags: &mut Vec<Diagnostic>,
) {
    if !table.is_valid_type(&alias.base) {
        diags.push(table::unknown_type_diag(
            &alias.name,
            alias.span,
            format!("unknown base type `{}` for type alias `{}`", alias.base, alias.name),
            &alias.base,
        ));
        return;
    }
    if has_alias_cycle(&alias.name, &alias.base, table) {
        diags.push(diag(
            &alias.name,
            alias.span,
            format!("cyclic type alias `{}` cannot refer to itself", alias.name),
            Some("use a concrete integer base type (`Int`, `Int8`..`Int128`, `UInt8`..`UInt128`)".to_string()),
        ));
        return;
    }
    if table.alias_base_width(&alias.base).is_none() {
        diags.push(diag(
            &alias.name,
            alias.span,
            format!(
                "type alias `{}` requires an integer scalar base type, got `{}`",
                alias.name, alias.base
            ),
            Some("use an integer type (`Int`, `Int8`..`Int128`, `UInt8`..`UInt128`)".to_string()),
        ));
        return;
    }
    let Some(pred) = &alias.predicate else {
        return;
    };
    let synth = FnDecl {
        sig: FnSig {
            name: alias.name.clone(),
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: Vec::new(),
            params: vec![Param {
                mode: ParamMode::Read,
                name: "self".to_string(),
                ty: alias.base.clone(),
                default: None,
                span: alias.span,
            }],
            ret: TypeExpr::unit(),
            effects: EffectSet::none(),
            namespace: alias.namespace.clone(),
            visibility: Visibility::Public,
            span: alias.span,
        },
        contracts: vec![ContractClause::Requires(pred.clone(), pred.span())],
        guarantees: Vec::new(),
        export_name: None,
        body: Vec::new(),
        target_overrides: Vec::new(),
    };
    let before = diags.len();
    check_fn(false, &synth, table, diags);
    for d in &mut diags[before..] {
        if d.message.starts_with("`requires` clause") {
            d.message = d.message.replacen(
                "`requires` clause",
                &format!("`where` predicate on type alias `{}`", alias.name),
                1,
            );
        }
    }
}

#[derive(Debug, Clone, Copy)]
enum ConstVal {
    Int(i128),
    Bool(bool),
}

fn eval_const_int_binop(op: BinOp, l: i128, r: i128, width: IntWidth) -> Option<ConstVal> {
    let bits = width.bit_width();
    let mask = if bits >= 128 { u128::MAX } else { (1_u128 << bits) - 1 };
    #[allow(clippy::cast_sign_loss)]
    let to_bits = |n: i128| (n as u128) & mask;
    #[allow(clippy::cast_possible_wrap)]
    let from_bits = |raw: u128| -> Option<i128> {
        let b = raw & mask;
        if bits == 128 {
            if width.is_signed() { Some(b as i128) } else { i128::try_from(b).ok() }
        } else if width.is_signed() && (b >> (bits - 1)) == 1 {
            Some((b as i128) - (1_i128 << bits))
        } else {
            Some(b as i128)
        }
    };
    match op {
        BinOp::Add => width.checked_add(l, r).ok().map(ConstVal::Int),
        BinOp::Sub => width.checked_sub(l, r).ok().map(ConstVal::Int),
        BinOp::Mul => width.checked_mul(l, r).ok().map(ConstVal::Int),
        BinOp::Div => width.checked_div(l, r).ok().map(ConstVal::Int),
        BinOp::Rem => width.checked_rem(l, r).ok().map(ConstVal::Int),
        BinOp::BitAnd => from_bits(to_bits(l) & to_bits(r)).map(ConstVal::Int),
        BinOp::BitOr => from_bits(to_bits(l) | to_bits(r)).map(ConstVal::Int),
        BinOp::BitXor => from_bits(to_bits(l) ^ to_bits(r)).map(ConstVal::Int),
        BinOp::Shl => {
            let shift = u32::try_from(r).ok().filter(|&s| s < bits)?;
            from_bits(to_bits(l) << shift).map(ConstVal::Int)
        }
        BinOp::Shr => {
            let shift = u32::try_from(r).ok().filter(|&s| s < bits)?;
            if width.is_signed() {
                l.checked_shr(shift).filter(|&v| width.in_range(v)).map(ConstVal::Int)
            } else {
                from_bits(to_bits(l) >> shift).map(ConstVal::Int)
            }
        }
        BinOp::Eq => Some(ConstVal::Bool(l == r)),
        BinOp::Ne => Some(ConstVal::Bool(l != r)),
        BinOp::Lt => Some(ConstVal::Bool(l < r)),
        BinOp::Le => Some(ConstVal::Bool(l <= r)),
        BinOp::Gt => Some(ConstVal::Bool(l > r)),
        BinOp::Ge => Some(ConstVal::Bool(l >= r)),
        BinOp::And | BinOp::Or | BinOp::Implies => None,
    }
}

// @sace-calls eval_const_int_binop
fn eval_const_expr(expr: &Expr, self_val: i128, width: IntWidth, depth: usize) -> Option<ConstVal> {
    if depth >= MAX_CHECK_DEPTH {
        return None;
    }
    match expr {
        Expr::Var(name, _) if name == "self" => Some(ConstVal::Int(self_val)),
        Expr::IntLit(n, _) => Some(ConstVal::Int(*n)),
        Expr::BoolLit(b, _) => Some(ConstVal::Bool(*b)),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => match eval_const_expr(expr, self_val, width, depth + 1)? {
            ConstVal::Int(v) => v.checked_neg().filter(|&n| width.in_range(n)).map(ConstVal::Int),
            ConstVal::Bool(_) => None,
        },
        Expr::Unary { op: UnaryOp::Not, expr, .. } => match eval_const_expr(expr, self_val, width, depth + 1)? {
            ConstVal::Bool(b) => Some(ConstVal::Bool(!b)),
            ConstVal::Int(_) => None,
        },
        Expr::Unary { op: UnaryOp::BitNot, expr, .. } => match eval_const_expr(expr, self_val, width, depth + 1)? {
            ConstVal::Int(v) => {
                if width.is_signed() {
                    Some(ConstVal::Int(!v))
                } else {
                    let bits = width.bit_width();
                    if bits >= 128 {
                        None
                    } else {
                        let mask = (1_i128 << bits) - 1;
                        Some(ConstVal::Int((!v) & mask))
                    }
                }
            }
            ConstVal::Bool(_) => None,
        },
        Expr::Cast { expr, ty, .. } => {
            let val = eval_const_expr(expr, self_val, width, depth + 1)?;
            if let (ConstVal::Int(v), TypeExpr::Named(n)) = (val, ty)
                && let Some(w) = IntWidth::from_type_name(n)
            {
                return w.in_range(v).then_some(ConstVal::Int(v));
            }
            None
        }
        Expr::Binary { op: BinOp::And, lhs, rhs, .. } => {
            let ConstVal::Bool(l) = eval_const_expr(lhs, self_val, width, depth + 1)? else {
                return None;
            };
            if !l {
                return Some(ConstVal::Bool(false));
            }
            let ConstVal::Bool(r) = eval_const_expr(rhs, self_val, width, depth + 1)? else {
                return None;
            };
            Some(ConstVal::Bool(r))
        }
        Expr::Binary { op: BinOp::Or, lhs, rhs, .. } => {
            let ConstVal::Bool(l) = eval_const_expr(lhs, self_val, width, depth + 1)? else {
                return None;
            };
            if l {
                return Some(ConstVal::Bool(true));
            }
            let ConstVal::Bool(r) = eval_const_expr(rhs, self_val, width, depth + 1)? else {
                return None;
            };
            Some(ConstVal::Bool(r))
        }
        Expr::Binary { op: BinOp::Implies, lhs, rhs, .. } => {
            let ConstVal::Bool(l) = eval_const_expr(lhs, self_val, width, depth + 1)? else {
                return None;
            };
            if !l {
                return Some(ConstVal::Bool(true));
            }
            let ConstVal::Bool(r) = eval_const_expr(rhs, self_val, width, depth + 1)? else {
                return None;
            };
            Some(ConstVal::Bool(r))
        }
        Expr::Binary { op, lhs, rhs, .. } => {
            let l = eval_const_expr(lhs, self_val, width, depth + 1)?;
            let r = eval_const_expr(rhs, self_val, width, depth + 1)?;
            match (l, r) {
                (ConstVal::Int(lv), ConstVal::Int(rv)) => eval_const_int_binop(*op, lv, rv, width),
                (ConstVal::Bool(lb), ConstVal::Bool(rb)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                    Some(ConstVal::Bool(if *op == BinOp::Eq { lb == rb } else { lb != rb }))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Evaluates a refined alias predicate statically on `self = self_val`.
/// Returns `None` if the predicate cannot be folded purely at compile time.
// @sace-calls eval_const_expr
#[must_use]
pub(super) fn eval_const_predicate(pred: &Expr, self_val: i128, width: IntWidth) -> Option<bool> {
    match eval_const_expr(pred, self_val, width, 0)? {
        ConstVal::Bool(b) => Some(b),
        ConstVal::Int(_) => None,
    }
}

/// Verifies that a compile-time integer constant `value` fits the base width AND satisfies
/// every refinement predicate along `target_ty`'s alias chain.
// @sace-calls eval_const_predicate
pub(super) fn check_refined_const_value(
    checker: &mut FnChecker<'_>,
    value: i128,
    target_ty: &TypeExpr,
    span: Span,
) -> bool {
    let Some(width) = checker.table.alias_base_width(target_ty) else {
        return true;
    };
    if !width.in_range(value) {
        checker.push(
            span,
            format!(
                "integer literal `{value}` is out of range for `{target_ty}` (valid range {}..={})",
                width.min_val(),
                width.wide_max()
            ),
            None,
        );
        return false;
    }
    for (alias_name, pred) in checker.table.alias_predicates(target_ty) {
        if eval_const_predicate(pred, value, width) == Some(false) {
            checker.push(
                span,
                format!(
                    "constant value `{value}` violates refinement predicate of `{alias_name}` (`{}`)",
                    format_expr(pred)
                ),
                None,
            );
            return false;
        }
    }
    true
}

/// Checks constant non-literal expressions (e.g. `1 - 1`, `0 as UInt16`) against a refined alias
/// boundary (`let`, assignment, `return`, call arg, constructor field, cast).
// @sace-calls check_refined_const_value
pub(super) fn check_refined_const_expr(
    checker: &mut FnChecker<'_>,
    expr: &Expr,
    target_ty: &TypeExpr,
    span: Span,
) -> bool {
    if !checker.table.is_refined_alias(target_ty) {
        return true;
    }
    // Bare integer literals were already validated by `check_int_literal` with `expected = Some(target_ty)`.
    if expr.integer_literal().is_some() {
        return true;
    }
    let val = match expr {
        Expr::Cast { expr: inner, .. } => match fold_const_int(inner, 0) {
            ConstInt::Value(v) => Some(v),
            _ => None,
        },
        other => match fold_const_int(other, 0) {
            ConstInt::Value(v) => Some(v),
            _ => None,
        },
    };
    match val {
        Some(v) => check_refined_const_value(checker, v, target_ty, span),
        None => true,
    }
}
