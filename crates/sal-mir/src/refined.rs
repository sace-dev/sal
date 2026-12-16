//! Refined bounded integer type alias contract propagation and constant-bound elision for `SAL-MIR`.
//!
//! After monomorphization (so lifted closures, dispatchers, and generic specializations all
//! receive contracts), every function parameter of refined alias type contributes its alias
//! predicate(s) as entry `requires` clauses (and post-state `ensures` for `edit` parameters),
//! every refined alias return type contributes exit `ensures` clauses over `result`, and every
//! `law` parameter of refined alias type contributes `law` `requires` clauses.

mod spec_lower;
mod subst;

pub use spec_lower::{canonical_alias_name, collect_refined_alias_specs, lower_refined_spec_module};

use sal_core::ast::{
    BinOp, ContractClause, Expr, Item, LawClause, Module, ParamMode, TypeAliasDecl, TypeExpr,
    UnaryOp,
};
use sal_core::numeric::IntWidth;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

const MAX_EVAL_DEPTH: usize = 128;

/// Index of all `Item::TypeAlias` declarations in a module, keyed by resolved name.
#[derive(Debug, Clone, Default)]
pub struct RefinedAliasMap {
    aliases: BTreeMap<String, TypeAliasDecl>,
}

impl RefinedAliasMap {
    /// Collect all `Item::TypeAlias` declarations from `module`.
    #[must_use]
    pub fn from_module(module: &Module) -> Self {
        let mut aliases = BTreeMap::new();
        for item in &module.items {
            if let Item::TypeAlias(t) = item {
                aliases.insert(t.name.clone(), t.clone());
            }
        }
        Self { aliases }
    }

    /// True when `name` is a declared refined/bounded type alias.
    #[must_use]
    pub fn contains(&self, name: &str) -> bool {
        self.aliases.contains_key(name)
    }

    /// Returns the alias name if `ty` directly names a declared `TypeAliasDecl`.
    #[must_use]
    pub fn alias_name<'a>(&self, ty: &'a TypeExpr) -> Option<&'a str> {
        match ty {
            TypeExpr::Named(n) if self.aliases.contains_key(n) => Some(n.as_str()),
            _ => None,
        }
    }

    /// Underlying integer width after peeling all `TypeAliasDecl` links (cycle-safe).
    #[must_use]
    pub fn base_width(&self, ty: &TypeExpr) -> Option<IntWidth> {
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        while let TypeExpr::Named(n) = cur
            && seen.insert(n.as_str())
            && let Some(alias) = self.aliases.get(n)
        {
            cur = &alias.base;
        }
        match cur {
            TypeExpr::Named(n) => IntWidth::from_type_name(n),
            _ => None,
        }
    }

    /// All predicates along the alias chain of `ty`, ordered from base-most to outermost.
    #[must_use]
    pub fn predicates_for(&self, ty: &TypeExpr) -> Vec<Expr> {
        let mut preds = Vec::new();
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        while let TypeExpr::Named(n) = cur
            && seen.insert(n.as_str())
            && let Some(alias) = self.aliases.get(n)
        {
            if let Some(pred) = &alias.predicate {
                preds.push(pred.clone());
            }
            cur = &alias.base;
        }
        preds.reverse();
        preds
    }
}

/// Capture-avoiding substitution replacing every free `Expr::Var("self", _)` inside `expr` with `rep`.
// @sace-calls subst_self_impl
#[must_use]
pub fn subst_self(expr: &Expr, rep: &Expr) -> Expr {
    subst::subst_self_impl(expr, rep)
}

/// Injects parameter `requires` and return/`edit`-parameter `ensures` contract clauses from every
/// refined `Item::TypeAlias` in `module`. Returns `Cow::Borrowed` when no refined aliases exist.
// @sace-calls subst_self
#[must_use]
pub fn propagate_refined_contracts(module: &Module) -> Cow<'_, Module> {
    let map = RefinedAliasMap::from_module(module);
    if !map.aliases.values().any(|a| a.predicate.is_some()) {
        return Cow::Borrowed(module);
    }
    let mut out = module.clone();
    for item in &mut out.items {
        match item {
            Item::Fn(f) if !f.sig.name.starts_with(crate::spec::SPEC_LAW_PREFIX) => {
                let mut reqs = Vec::new();
                let mut enss = Vec::new();
                for p in &f.sig.params {
                    let var = Expr::Var(p.name.clone(), p.span);
                    for pred in map.predicates_for(&p.ty) {
                        reqs.push(ContractClause::Requires(subst_self(&pred, &var), p.span));
                        if p.mode == ParamMode::Edit {
                            enss.push(ContractClause::Ensures(subst_self(&pred, &var), p.span));
                        }
                    }
                }
                let res_var = Expr::Var("result".to_string(), f.sig.span);
                for pred in map.predicates_for(&f.sig.ret) {
                    enss.push(ContractClause::Ensures(subst_self(&pred, &res_var), f.sig.span));
                }
                if !reqs.is_empty() {
                    reqs.append(&mut f.contracts);
                    f.contracts = reqs;
                }
                f.contracts.extend(enss);
            }
            Item::Law(l) => {
                let mut reqs = Vec::new();
                for p in &l.params {
                    let var = Expr::Var(p.name.clone(), p.span);
                    for pred in map.predicates_for(&p.ty) {
                        reqs.push(LawClause::Requires(subst_self(&pred, &var), p.span));
                    }
                }
                if !reqs.is_empty() {
                    reqs.append(&mut l.clauses);
                    l.clauses = reqs;
                }
            }
            _ => {}
        }
    }
    Cow::Owned(out)
}

#[derive(Clone, Copy)]
enum EvalVal {
    Int(i128),
    Bool(bool),
}

fn eval_int_binop(op: BinOp, l: i128, r: i128, width: IntWidth) -> Option<EvalVal> {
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
        BinOp::Add => width.checked_add(l, r).ok().map(EvalVal::Int),
        BinOp::Sub => width.checked_sub(l, r).ok().map(EvalVal::Int),
        BinOp::Mul => width.checked_mul(l, r).ok().map(EvalVal::Int),
        BinOp::Div => width.checked_div(l, r).ok().map(EvalVal::Int),
        BinOp::Rem => width.checked_rem(l, r).ok().map(EvalVal::Int),
        BinOp::BitAnd => from_bits(to_bits(l) & to_bits(r)).map(EvalVal::Int),
        BinOp::BitOr => from_bits(to_bits(l) | to_bits(r)).map(EvalVal::Int),
        BinOp::BitXor => from_bits(to_bits(l) ^ to_bits(r)).map(EvalVal::Int),
        BinOp::Shl => {
            let shift = u32::try_from(r).ok().filter(|&s| s < bits)?;
            from_bits(to_bits(l) << shift).map(EvalVal::Int)
        }
        BinOp::Shr => {
            let shift = u32::try_from(r).ok().filter(|&s| s < bits)?;
            if width.is_signed() {
                l.checked_shr(shift).filter(|&v| width.in_range(v)).map(EvalVal::Int)
            } else {
                from_bits(to_bits(l) >> shift).map(EvalVal::Int)
            }
        }
        BinOp::Eq => Some(EvalVal::Bool(l == r)),
        BinOp::Ne => Some(EvalVal::Bool(l != r)),
        BinOp::Lt => Some(EvalVal::Bool(l < r)),
        BinOp::Le => Some(EvalVal::Bool(l <= r)),
        BinOp::Gt => Some(EvalVal::Bool(l > r)),
        BinOp::Ge => Some(EvalVal::Bool(l >= r)),
        BinOp::And | BinOp::Or | BinOp::Implies => None,
    }
}

// @sace-calls eval_int_binop
fn eval_pred_expr(expr: &Expr, self_val: i128, width: IntWidth, depth: usize) -> Option<EvalVal> {
    if depth >= MAX_EVAL_DEPTH {
        return None;
    }
    match expr {
        Expr::Var(n, _) if n == "self" => Some(EvalVal::Int(self_val)),
        Expr::IntLit(n, _) => Some(EvalVal::Int(*n)),
        Expr::BoolLit(b, _) => Some(EvalVal::Bool(*b)),
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => match eval_pred_expr(expr, self_val, width, depth + 1)? {
            EvalVal::Int(v) => v.checked_neg().filter(|&n| width.in_range(n)).map(EvalVal::Int),
            EvalVal::Bool(_) => None,
        },
        Expr::Unary { op: UnaryOp::Not, expr, .. } => match eval_pred_expr(expr, self_val, width, depth + 1)? {
            EvalVal::Bool(b) => Some(EvalVal::Bool(!b)),
            EvalVal::Int(_) => None,
        },
        Expr::Binary { op: BinOp::And, lhs, rhs, .. } => match eval_pred_expr(lhs, self_val, width, depth + 1)? {
            EvalVal::Bool(false) => Some(EvalVal::Bool(false)),
            EvalVal::Bool(true) => eval_pred_expr(rhs, self_val, width, depth + 1),
            EvalVal::Int(_) => None,
        },
        Expr::Binary { op: BinOp::Or, lhs, rhs, .. } => match eval_pred_expr(lhs, self_val, width, depth + 1)? {
            EvalVal::Bool(true) => Some(EvalVal::Bool(true)),
            EvalVal::Bool(false) => eval_pred_expr(rhs, self_val, width, depth + 1),
            EvalVal::Int(_) => None,
        },
        Expr::Binary { op: BinOp::Implies, lhs, rhs, .. } => match eval_pred_expr(lhs, self_val, width, depth + 1)? {
            EvalVal::Bool(false) => Some(EvalVal::Bool(true)),
            EvalVal::Bool(true) => eval_pred_expr(rhs, self_val, width, depth + 1),
            EvalVal::Int(_) => None,
        },
        Expr::Binary { op, lhs, rhs, .. } => match (
            eval_pred_expr(lhs, self_val, width, depth + 1)?,
            eval_pred_expr(rhs, self_val, width, depth + 1)?,
        ) {
            (EvalVal::Int(l), EvalVal::Int(r)) => eval_int_binop(*op, l, r, width),
            (EvalVal::Bool(l), EvalVal::Bool(r)) if matches!(op, BinOp::Eq | BinOp::Ne) => {
                Some(EvalVal::Bool(if *op == BinOp::Eq { l == r } else { l != r }))
            }
            _ => None,
        },
        _ => None,
    }
}

/// True when `expr` is a compile-time integer literal that fits `target_ty`'s base width and
/// statically satisfies every refinement predicate along `target_ty`'s alias chain.
// @sace-calls eval_pred_expr
#[must_use]
pub fn const_satisfies_alias(expr: &Expr, target_ty: &TypeExpr, map: &RefinedAliasMap) -> bool {
    let Some(val) = expr.integer_literal() else {
        return false;
    };
    let Some(width) = map.base_width(target_ty) else {
        return false;
    };
    if !width.in_range(val) {
        return false;
    }
    map.predicates_for(target_ty)
        .iter()
        .all(|pred| matches!(eval_pred_expr(pred, val, width, 0), Some(EvalVal::Bool(true))))
}

/// Injects refined-alias `LawClause::Requires` on `Item::Law` parameters prior to
/// `spec_law_predicates`, leaving all item names and namespaces untouched.
// @sace-calls subst_self
#[must_use]
pub fn propagate_law_refined_contracts(module: &Module) -> Cow<'_, Module> {
    let has_alias = module.items.iter().any(|i| matches!(i, Item::TypeAlias(t) if t.predicate.is_some()));
    let has_law = module.items.iter().any(|i| matches!(i, Item::Law(_)));
    if !has_alias || !has_law {
        return Cow::Borrowed(module);
    }
    let map = RefinedAliasMap::from_module(module);
    let mut out = module.clone();
    for item in &mut out.items {
        if let Item::Law(l) = item {
            let mut reqs = Vec::new();
            for p in &l.params {
                let var = Expr::Var(p.name.clone(), p.span);
                for pred in map.predicates_for(&p.ty) {
                    reqs.push(LawClause::Requires(subst_self(&pred, &var), p.span));
                }
            }
            if !reqs.is_empty() {
                reqs.append(&mut l.clauses);
                l.clauses = reqs;
            }
        }
    }
    Cow::Owned(out)
}
