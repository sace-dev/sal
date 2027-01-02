//! Gleam-style lowercase opaque generics: type validity under a type-parameter scope,
//! instantiation of generic `record` / `choice` declarations, and call-site inference by
//! unification against explicit type arguments, the contextual type and argument types.

use super::SymbolTable;
use crate::builtins::types;
use crate::ast::{ChoiceVariant, EffectSet, Field, FnParamType, FnSig, ParamMode, TypeExpr, is_type_param_name};
use std::collections::{BTreeMap, BTreeSet};

/// Arity of a built-in generic type constructor; `None` for non-built-ins.
/// `Array<T>` and `Bytes<..>` keep their historical permissive spellings.
pub(super) fn builtin_generic_arity(name: &str) -> Option<Option<usize>> {
    types::generic_arity(name)
}

/// Substitution binding each of `params` to the matching entry of `args`.
pub(super) fn bind_params(params: &[String], args: &[TypeExpr]) -> BTreeMap<String, TypeExpr> {
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

impl SymbolTable {
    /// A copy of the table whose type-parameter scope is `sig`'s. A parameter is copyable
    /// only when some `read`/`edit` parameter physically holds a value of it, so a linear
    /// instantiation would make that parameter linear too (and uncopyable by the caller).
    /// Every other parameter, including phantom ones (`Tag<a>` without an `a` field), may be
    /// a linear `must` type: the body treats it as linear (`take` / `return` / `match` once).
    #[must_use]
    // @sace-calls scoped_for_decl
    // @sace-calls physically_contains
    pub fn scoped_for_sig(&self, sig: &FnSig) -> Self {
        let copyable = |p: &String| {
            sig.params.iter().any(|param| param.mode != ParamMode::Take && self.physically_contains(&param.ty, p))
        };
        let mut scoped = self.scoped_for_decl(&sig.type_params);
        scoped.linear_params = sig.type_params.iter().filter(|p| !copyable(p)).cloned().collect();
        scoped
    }

    /// A copy of the table with `params` in scope as opaque type parameters.
    #[must_use]
    pub fn scoped_for_decl(&self, params: &[String]) -> Self {
        let mut scoped = self.clone();
        scoped.scope_params = params
            .iter()
            .map(|p| crate::ast::type_param_name(p).to_string())
            .collect();
        scoped.linear_params = BTreeSet::new();
        scoped
    }

    /// Declared type parameters of a user `record` or `choice`.
    #[must_use]
    pub fn decl_type_params(&self, name: &str) -> Option<&[String]> {
        self.records
            .get(name)
            .map(|r| r.type_params.as_slice())
            .or_else(|| self.choices.get(name).map(|c| c.type_params.as_slice()))
    }

    /// Validity of `ty` with `scope` type parameters bound.
    // @sace-calls decl_type_params
    // @sace-calls is_valid_type_in
    pub(super) fn is_valid_type_in(&self, ty: &TypeExpr, scope: &[String]) -> bool {
        match ty {
            TypeExpr::Named(n) if is_type_param_name(n) => scope.contains(n),
            TypeExpr::Named(n) => {
                types::has_flag(n, types::SCALAR)
                    || n == super::fibers::SCOPE_TYPE
                    || self.units.contains_key(n)
                    || self.type_aliases.contains_key(n)
                    || self.decl_type_params(n).is_some_and(<[String]>::is_empty)
            }
            TypeExpr::Generic { name, args } => {
                let arity_ok = match builtin_generic_arity(name) {
                    Some(Some(arity)) => arity == args.len(),
                    Some(None) => true,
                    None => self.decl_type_params(name).is_some_and(|p| !p.is_empty() && p.len() == args.len()),
                };
                arity_ok && args.iter().all(|a| self.is_valid_type_in(a, scope))
            }
            TypeExpr::Array { elem, size } => *size != 0 && self.is_valid_type_in(elem, scope),
            TypeExpr::IntLit(_) => true,
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.is_valid_type_in(lhs, scope) && self.is_valid_type_in(rhs, scope)
            }
            TypeExpr::Group(inner) => self.is_valid_type_in(inner, scope),
            TypeExpr::Fn { params, ret, effects, .. } => {
                params.iter().all(|p| self.is_valid_type_in(&p.ty, scope))
                    && self.is_valid_type_in(ret, scope)
                    && effects.effects.iter().all(|e| EffectSet::is_valid_effect(e))
            }
        }
    }

    /// Substitution instantiating a user generic declaration at `ty` (empty when non-generic).
    // @sace-calls decl_type_params
    fn instance_subst(&self, ty: &TypeExpr) -> Option<(String, BTreeMap<String, TypeExpr>)> {
        match ty {
            TypeExpr::Named(n) => Some((n.clone(), BTreeMap::new())),
            TypeExpr::Generic { name, args } => {
                let params = self.decl_type_params(name)?;
                (params.len() == args.len()).then(|| (name.clone(), bind_params(params, args)))
            }
            TypeExpr::Array { .. }
            | TypeExpr::Fn { .. }
            | TypeExpr::IntLit(_)
            | TypeExpr::Binary { .. }
            | TypeExpr::Group(_) => None,
        }
    }

    /// Fields of the record denoted by `ty` (`Point`, `Box<Int32>`) with type arguments
    /// substituted, plus the record's name.
    #[must_use]
    // @sace-calls instance_subst
    pub fn record_instance(&self, ty: &TypeExpr) -> Option<(String, Vec<Field>)> {
        let (name, subst) = self.instance_subst(ty)?;
        let record = self.records.get(&name)?;
        let fields = record.fields.iter().map(|f| Field { ty: f.ty.substitute(&subst), ..f.clone() }).collect();
        Some((name, fields))
    }

    /// Variants of the choice denoted by `ty` (`Color`, `Pair<Int, String>`) with type
    /// arguments substituted into every payload field, plus the choice's name.
    #[must_use]
    // @sace-calls instance_subst
    pub fn choice_instance(&self, ty: &TypeExpr) -> Option<(String, Vec<ChoiceVariant>)> {
        let (name, subst) = self.instance_subst(ty)?;
        let choice = self.choices.get(&name)?;
        let variants = choice
            .variants
            .iter()
            .map(|v| ChoiceVariant {
                fields: v.fields.iter().map(|f| Field { ty: f.ty.substitute(&subst), ..f.clone() }).collect(),
                ..v.clone()
            })
            .collect();
        Some((name, variants))
    }

    /// The type of a generic declaration's own instantiation (`Box<a>` for `record Box<a>`).
    #[must_use]
    pub fn decl_self_type(name: &str, params: &[String]) -> TypeExpr {
        if params.is_empty() {
            TypeExpr::named(name)
        } else {
            TypeExpr::Generic { name: name.to_string(), args: params.iter().map(TypeExpr::named).collect() }
        }
    }

    /// `ty` with `Int64` / `Float64` spelled as their canonical `Int` / `Float` everywhere,
    /// including inside function types (parameter modes, effects and `once` are kept; the
    /// effect set is already ordered).
    #[must_use]
    // @sace-calls canonical_type_name
    pub fn canon_type(ty: &TypeExpr) -> TypeExpr {
        match ty {
            TypeExpr::Named(name) => TypeExpr::Named(Self::canonical_type_name(name).to_string()),
            TypeExpr::Generic { name, args } => {
                TypeExpr::Generic { name: name.clone(), args: args.iter().map(Self::canon_type).collect() }
            }
            TypeExpr::Array { elem, size } => TypeExpr::Array { elem: Box::new(Self::canon_type(elem)), size: *size },
            TypeExpr::IntLit(n) => TypeExpr::IntLit(*n),
            TypeExpr::Binary { op, lhs, rhs } => TypeExpr::Binary {
                op: *op,
                lhs: Box::new(Self::canon_type(lhs)),
                rhs: Box::new(Self::canon_type(rhs)),
            },
            TypeExpr::Group(inner) => TypeExpr::Group(Box::new(Self::canon_type(inner))),
            TypeExpr::Fn { params, ret, effects, once, .. } => TypeExpr::Fn {
                params: params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: Self::canon_type(&p.ty) }).collect(),
                ret: Box::new(Self::canon_type(ret)),
                effects: effects.clone(),
                once: *once,
                contracts: Box::default(),
            },
        }
    }
}

/// Call-site inference state: the callee's type parameters and their bindings so far.
#[derive(Debug, Clone, Default)]
pub(super) struct Infer {
    pub(super) vars: Vec<String>,
    pub(super) subst: BTreeMap<String, TypeExpr>,
}

impl Infer {
    pub(super) fn new(vars: &[String]) -> Self {
        Self { vars: vars.to_vec(), subst: BTreeMap::new() }
    }

    /// `ty` with every inference variable substituted, or `None` while one is unbound.
    pub(super) fn resolve(&self, ty: &TypeExpr) -> Option<TypeExpr> {
        let mut found = Vec::new();
        ty.collect_type_params(&mut found);
        found
            .iter()
            .all(|v| !self.vars.contains(v) || self.subst.contains_key(v))
            .then(|| ty.substitute(&self.subst))
    }

    /// Inference variables still unbound, in declaration order.
    pub(super) fn unbound(&self) -> Vec<&String> {
        self.vars.iter().filter(|v| !self.subst.contains_key(*v)).collect()
    }

        /// Unifies the callee-side `pattern` with the caller-side `actual`, binding variables.
    /// Caller types are rigid: a caller's own type parameter named like one of ours is a
    /// distinct opaque type, because bindings are substituted exactly once. Inside compound
    /// types (`Generic`, `Array`, `Fn`), refined type aliases are invariant.
    // @sace-calls is_never
    // @sace-calls types_alias_equal
    // @sace-calls types_equal
    pub(super) fn unify(&mut self, table: &SymbolTable, pattern: &TypeExpr, actual: &TypeExpr) -> bool {
        fn go(inf: &mut Infer, table: &SymbolTable, pattern: &TypeExpr, actual: &TypeExpr, strict: bool) -> bool {
            if super::branch_expr::is_never(actual) {
                return true;
            }
            match (pattern, actual) {
                (TypeExpr::Named(v), _) if inf.vars.contains(v) => match inf.subst.get(v) {
                    Some(bound) => {
                        if strict {
                            table.types_alias_equal(bound, actual)
                        } else {
                            table.types_equal(bound, actual)
                        }
                    }
                    None => {
                        inf.subst.insert(v.clone(), actual.clone());
                        true
                    }
                },
                (TypeExpr::Generic { name: pn, args: pa }, TypeExpr::Generic { name: an, args: aa }) => {
                    pn == an && pa.len() == aa.len() && pa.iter().zip(aa).all(|(p, a)| go(inf, table, p, a, true))
                }
                (TypeExpr::Array { elem: pe, size: ps }, TypeExpr::Array { elem: ae, size: asz }) => {
                    ps == asz && go(inf, table, pe, ae, true)
                }
                // Function types unify slot by slot (same modes); the actual effects must stay
                // within the pattern's and a single-use `FnOnce` only fits a `FnOnce` pattern.
                (
                    TypeExpr::Fn { params: pp, ret: pr, effects: pe, once: po, .. },
                    TypeExpr::Fn { params: ap, ret: ar, effects: ae, once: ao, .. },
                ) => {
                    pp.len() == ap.len()
                        && pp.iter().zip(ap).all(|(p, a)| p.mode == a.mode && go(inf, table, &p.ty, &a.ty, true))
                        && go(inf, table, pr, ar, true)
                        && ae.is_subset_of(pe)
                        && (!*ao || *po)
                }
                _ => {
                    if strict {
                        table.types_alias_equal(pattern, actual)
                    } else {
                        table.types_equal(pattern, actual)
                    }
                }
            }
        }
        go(self, table, pattern, actual, false)
    }
}
