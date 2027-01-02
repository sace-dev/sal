//! Function-type subtyping (`Fn` / `FnOnce`, effect widening) and the signatures calls
//! through function values are checked against.
//!
//! A function value of type `actual` may stand where `expected` is wanted when both have
//! the same parameter modes and types and the same result, `actual`'s effects are a subset
//! of `expected`'s, and `actual` is single-use only if `expected` is: `Fn` widens to
//! `FnOnce`, never the reverse. Every value-flow position uses this one relation: `let`,
//! assignment, `return`, constructor fields, array elements, call arguments and the join of
//! `if` / `match` branch values.
//!
//! Higher-order calls follow `SuspendPoly.lean`: a function is checked once against the
//! declared types of its non-escaping (`read`) callback parameters, and each call
//! `ho(cb)` is charged `instSig(ho, cb) = sig(ho) ∪ sig(cb)` at the call site. So a callback
//! whose effects exceed the parameter's declared effects is accepted exactly when the caller
//! declares them. Escaping callbacks (`take`, stored, returned) keep strict effect subtyping.
//!
//! First-class `Fn` values are defunctionalized by `sal-mir` into one family per erased
//! signature, so a closure with `edit` captures (updated in place only by static calls) can't
//! be one (`P1-18`), and neither can a closure capturing a value of its own family (`P1-19`).

use super::branch_expr::is_never;
use super::{FnChecker, SymbolTable};
use crate::ast::{CallArg, EffectSet, Expr, FnParamType, FnSig, Param, ParamMode, Span, TypeExpr, Visibility};
use std::collections::BTreeSet;

/// The signature a call through a function value of type `ty` is checked against.
pub(super) fn fn_value_sig(name: &str, ty: &TypeExpr, span: Span) -> Option<FnSig> {
    let TypeExpr::Fn { params, ret, effects, .. } = ty else { return None };
    Some(FnSig {
        name: name.to_string(),
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        params: params
            .iter()
            .enumerate()
            .map(|(i, p)| Param { mode: p.mode, name: format!("arg{}", i + 1), ty: p.ty.clone(), default: None, span })
            .collect(),
        ret: ret.as_ref().clone(),
        effects: effects.as_ref().clone(),
        namespace: Vec::new(),
        visibility: Visibility::Public,
        span,
    })
}

/// A single-use `FnOnce` function type.
pub(super) fn is_once(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Fn { once: true, .. })
}

impl SymbolTable {
        /// `actual` and `expected` are function types of the same shape: equal parameter modes
    /// and types (invariant in refined type aliases) and an equal result, whatever their
    /// effects and single-use flags.
    // @sace-calls types_alias_equal
    pub(super) fn same_fn_shape(&self, actual: &TypeExpr, expected: &TypeExpr) -> bool {
        match (actual, expected) {
            (TypeExpr::Fn { params: pa, ret: ra, .. }, TypeExpr::Fn { params: pe, ret: re, .. }) => {
                pa.len() == pe.len()
                    && pa.iter().zip(pe).all(|(a, e)| a.mode == e.mode && self.types_alias_equal(&a.ty, &e.ty))
                    && self.types_alias_equal(ra, re)
            }
            _ => false,
        }
    }

    /// `actual` may be passed where `expected` is wanted: the same type, or a function type
    /// with identical parameters and result whose effects are a subset and which is
    /// single-use only if `expected` is (`Fn` widens to `FnOnce`, never the reverse).
    // @sace-calls same_fn_shape
    pub(super) fn type_assignable(&self, actual: &TypeExpr, expected: &TypeExpr) -> bool {
        match (actual, expected) {
            (
                TypeExpr::Fn { effects: ea, once: oa, .. },
                TypeExpr::Fn { effects: ee, once: oe, .. },
            ) => self.same_fn_shape(actual, expected) && ea.is_subset_of(ee) && (!oa || *oe),
            _ => self.types_equal(actual, expected),
        }
    }

    /// The least common type of two values flowing to one place (branch results, array
    /// elements): the wider of the two when one is assignable to the other. The diverging
    /// `Never` type joins with anything as the other type.
    // @sace-calls type_assignable
    // @sace-calls is_never
    pub(super) fn type_join(&self, a: &TypeExpr, b: &TypeExpr) -> Option<TypeExpr> {
        if is_never(a) {
            return Some(b.clone());
        }
        if is_never(b) || self.type_assignable(b, a) {
            return Some(a.clone());
        }
        self.type_assignable(a, b).then(|| b.clone())
    }
}

/// A non-escaping, effect-polymorphic callback parameter: a `read` parameter declared with a
/// function type, or a `take` parameter declared `FnOnce` (P2-17a: it is consumed by its call,
/// and like a borrowed callback it never escapes, see `is_borrowed_fn_param`). An opaque type
/// parameter `a`, an `edit` callback or a `take` reusable `Fn` does not qualify.
pub(super) fn is_ho_param(param: &Param) -> bool {
    match (&param.ty, param.mode) {
        (TypeExpr::Fn { .. }, ParamMode::Read) => true,
        (TypeExpr::Fn { once, .. }, ParamMode::Take) => *once,
        _ => false,
    }
}

/// `actual` with its effects clamped to `pattern`'s, so generic inference binds type
/// parameters by shape alone; the effects are then charged by `check_arg_assignable`.
pub(super) fn clamp_effects(actual: &TypeExpr, pattern: &TypeExpr) -> TypeExpr {
    match (actual, pattern) {
        (TypeExpr::Fn { params, ret, effects, once, contracts }, TypeExpr::Fn { effects: allowed, .. }) => TypeExpr::Fn {
            params: params.clone(),
            ret: ret.clone(),
            effects: Box::new(EffectSet { effects: effects.effects.intersection(&allowed.effects).cloned().collect() }),
            once: *once,
            contracts: contracts.clone(),
        },
        _ => actual.clone(),
    }
}

impl FnChecker<'_> {
        /// Checks argument type `actual` against the (instantiated) parameter type `want`. A
    /// callback for a non-escaping `read` function parameter need only match its shape: its
    /// whole effect set is charged to this call (`SuspendPoly`), except when forwarding this
    /// function's own borrowed callback, whose declared effects were charged where it was
    /// created, so only effects beyond `want`'s are charged then.
    ///
    /// For `edit` parameters, exact nominal alias equality (`types_alias_equal`) is required
    /// so a callee cannot widen or narrow away a place's refinement invariant.
    // @sace-calls is_ho_param
    // @sace-calls same_fn_shape
    // @sace-calls type_assignable
    // @sace-calls types_alias_equal
    // @sace-calls is_own_param
    // @sace-calls inst_ho_effects
    // @sace-calls may_suspend
    // @sace-calls is_container_builtin
    pub(super) fn check_arg_assignable(&mut self, sig: &FnSig, arg: &CallArg, param: &Param, actual: &TypeExpr, want: &TypeExpr) {
        if param.mode == ParamMode::Edit && !self.table.types_alias_equal(actual, want) {
            self.push(
                arg.span,
                format!(
                    "argument `{}` to `{}` is an `edit` parameter expecting exact type `{want}`, got `{actual}`",
                    param.name, sig.name
                ),
                Some("`edit` parameters require exact nominal type equality and cannot widen or narrow refined aliases".to_string()),
            );
            return;
        }
        let assignable = self.table.type_assignable(actual, want);
        let mismatch = format!("argument `{}` to `{}` expects `{want}`, got `{actual}`", param.name, sig.name);
        let (TypeExpr::Fn { effects: cb, once: oa, .. }, TypeExpr::Fn { effects: declared, once: oe, .. }) = (actual, want) else {
            if !assignable {
                self.push(arg.span, mismatch, None);
            }
            return;
        };
        // A container builtin stores a function argument as an element: no effect widening.
        let stored = super::containers::is_container_builtin(&sig.name) && !self.table.functions.contains_key(&sig.name);
        if stored || !is_ho_param(param) || !self.table.same_fn_shape(actual, want) || (*oa && !*oe) {
            if !assignable {
                self.push(arg.span, mismatch, None);
            }
            return;
        }
        let forwarded = match &arg.expr {
            Expr::Var(name, _) => self.locals.get(name).is_some_and(|b| self.is_own_param(name, b)),
            _ => false,
        };
        let charged = if forwarded {
            EffectSet { effects: cb.effects.difference(&declared.effects).cloned().collect() }
        } else {
            cb.as_ref().clone()
        };
        let inst = SymbolTable::inst_ho_effects(&sig.effects, &charged);
        let (have, own) = (&self.sig.effects.effects, &sig.effects.effects);
        let missing: Vec<&String> = inst.effects.iter().filter(|e| !have.contains(*e) && !own.contains(*e)).collect();
        if missing.is_empty() {
            return;
        }
        let suspend = if SymbolTable::may_suspend(&inst) && !SymbolTable::may_suspend(&self.sig.effects) { " and may suspend" } else { "" };
        let prefix = if assignable { String::new() } else { format!("{mismatch}: ") };
        let message = format!(
            "{prefix}higher-order effect violation: `{}` (effects {}) passes a callback with effects {charged} to `{}`, so the call has effects {inst}{suspend}; missing {missing:?}",
            self.sig.name, self.sig.effects, sig.name
        );
        let hint = format!("add the callback's effects to `{}` or pass a callback within `{want}`", self.sig.name);
        self.push(arg.span, message, Some(hint));
    }
}

/// Canonical `ty` with every function type's effects and `FnOnce` flag dropped: the erased ABI
/// `sal-mir` keys a closure family on (parameter modes and types, and the result).
// @sace-calls canon_type
pub(super) fn erase_fn(ty: &TypeExpr) -> TypeExpr {
    match ty {
        TypeExpr::Fn { params, ret, .. } => TypeExpr::Fn {
            params: params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: erase_fn(&p.ty) }).collect(),
            ret: Box::new(erase_fn(ret)),
            effects: Box::new(EffectSet::none()),
            once: false,
            contracts: Box::default(),
        },
        TypeExpr::Generic { name, args } => TypeExpr::Generic { name: name.clone(), args: args.iter().map(erase_fn).collect() },
        TypeExpr::Array { elem, size } => TypeExpr::Array { elem: Box::new(erase_fn(elem)), size: *size },
        TypeExpr::Named(_) => SymbolTable::canon_type(ty),
        TypeExpr::IntLit(n) => TypeExpr::IntLit(*n),
        TypeExpr::Binary { op, lhs, rhs } => TypeExpr::Binary {
            op: *op,
            lhs: Box::new(erase_fn(lhs)),
            rhs: Box::new(erase_fn(rhs)),
        },
        TypeExpr::Group(inner) => TypeExpr::Group(Box::new(erase_fn(inner))),
    }
}

/// The erased family of a closure literal with `params` returning `ret`.
// @sace-calls erase_fn
pub(super) fn erased_closure_type(params: &[Param], ret: &TypeExpr) -> TypeExpr {
    let params = params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: p.ty.clone() }).collect();
    erase_fn(&TypeExpr::Fn { params, ret: Box::new(ret.clone()), effects: Box::new(EffectSet::none()), once: false, contracts: Box::default() })
}

/// `ty` holds a function of erased family `own` outside any `Own` box (through containers,
/// options, arrays and record / choice fields, expanding each instantiation once): a closure
/// of type `own` capturing it would be a payload of its own family.
// @sace-calls erase_fn
// @sace-calls record_instance
// @sace-calls choice_instance
pub(super) fn holds_family(table: &SymbolTable, ty: &TypeExpr, own: &TypeExpr, seen: &mut BTreeSet<String>, depth: usize) -> bool {
    match ty {
        TypeExpr::Fn { .. } => return erase_fn(ty) == *own,
        TypeExpr::Array { elem, .. } => return holds_family(table, elem, own, seen, depth),
        TypeExpr::Generic { name, .. } if name == "Own" => return false,
        TypeExpr::Generic { args, .. } if args.iter().any(|a| holds_family(table, a, own, seen, depth)) => return true,
        TypeExpr::Generic { .. }
        | TypeExpr::Named(_)
        | TypeExpr::IntLit(_)
        | TypeExpr::Binary { .. }
        | TypeExpr::Group(_) => {}
    }
    const MAX_FN_HOLDER_DEPTH: usize = 64;
    if depth >= MAX_FN_HOLDER_DEPTH || !seen.insert(ty.to_string()) {
        return false;
    }
    let record = table.record_instance(ty).map(|(_, fields)| fields).unwrap_or_default();
    let choice = table.choice_instance(ty).map(|(_, variants)| variants).unwrap_or_default();
    let mut fields = record.into_iter().chain(choice.into_iter().flat_map(|v| v.fields));
    fields.any(|f| holds_family(table, &f.ty, own, seen, depth + 1))
}

impl FnChecker<'_> {
    /// Rejects a closure holding `edit` captures where it would be a first-class `Fn` value
    /// (`what`): only a `let`-bound or directly passed closure updates its captures in place.
    // @sace-calls closure_edit_origins
    pub(super) fn check_first_class_edits(&mut self, expr: &Expr, what: &str) {
        let Some((name, _)) = self.closure_edit_origins(expr).into_iter().next() else { return };
        self.push(
            expr.span(),
            format!("a closure capturing `{name}` by `edit` cannot {what}"),
            Some("call the chosen closure inside each branch, or bind each closure with its own `let`".to_string()),
        );
    }
}

impl FnChecker<'_> {
    /// Whether the callee `callee` may keep its `take` argument `index`: not when the declared
    /// parameter is an effect-polymorphic `take` `FnOnce` (P2-17a), which never escapes the
    /// callee (it may only call it or forward it to another such parameter).
    // @sace-calls is_ho_param
    // @sace-calls shadowed_callee
    pub(super) fn keeps_take_arg(&self, callee: &str, index: usize) -> bool {
        if self.locals.contains_key(callee) {
            return true;
        }
        let declared = self.shadowed_callee(callee).unwrap_or_else(|| callee.to_string());
        !self.table.functions.get(&declared).and_then(|s| s.params.get(index)).is_some_and(is_ho_param)
    }
}
