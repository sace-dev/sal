//! Structural type properties (`must` linearity, `Secret` taint, floats, opaque type
//! parameters, borrowed slices) computed over the types a value physically contains.
//!
//! Generic `record` / `choice` instantiations are expanded by substituting their concrete
//! type arguments into the declared fields, so `Box<AuthToken>` is linear `must` and
//! `Box<Secret<Int>>` is tainted. A `seen` set over whole type expressions guards
//! recursive (`Own<T>`-indirected) declarations.

use super::SymbolTable;
use crate::ast::{TypeExpr, is_type_param_name};
use crate::builtins::types;
use std::collections::BTreeSet;

/// Upper bound on distinct types expanded for one query; non-regular recursion
/// (`record R<a> { next: Own<R<List<a>>> }`) is cut off here and answered conservatively.
const MAX_EXPANDED_TYPES: usize = 1024;

/// Whether the walk found a match, or gave up at [`MAX_EXPANDED_TYPES`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Walk {
    Found,
    NotFound,
    Truncated,
}

impl SymbolTable {
    /// Types directly contained in a value of type `ty`, with generic arguments substituted.
    // @sace-calls choice_instance
    // @sace-calls record_instance
    pub(super) fn contained_types(&self, ty: &TypeExpr) -> Vec<TypeExpr> {
        match ty {
            TypeExpr::Named(n) => {
                if let Some(u) = self.units.get(n) {
                    vec![u.base.clone()]
                } else if let Some(t) = self.type_aliases.get(n) {
                    vec![t.base.clone()]
                } else if let Some((_, fields)) = self.record_instance(ty) {
                    fields.into_iter().map(|f| f.ty).collect()
                } else if let Some((_, variants)) = self.choice_instance(ty) {
                    variants.into_iter().flat_map(|v| v.fields.into_iter().map(|f| f.ty)).collect()
                } else {
                    Vec::new()
                }
            }
            TypeExpr::Generic { args, .. } => {
                if let Some((_, fields)) = self.record_instance(ty) {
                    fields.into_iter().map(|f| f.ty).collect()
                } else if let Some((_, variants)) = self.choice_instance(ty) {
                    variants.into_iter().flat_map(|v| v.fields.into_iter().map(|f| f.ty)).collect()
                } else {
                    args.clone()
                }
            }
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => vec![elem.as_ref().clone()],
            TypeExpr::Binary { lhs, rhs, .. } => vec![lhs.as_ref().clone(), rhs.as_ref().clone()],
            TypeExpr::Fn { .. } | TypeExpr::IntLit(_) => Vec::new(),
        }
    }

    // @sace-calls contained_types
    fn walk_types(&self, ty: &TypeExpr, hit: impl Fn(&Self, &TypeExpr) -> bool) -> Walk {
        let mut seen: BTreeSet<TypeExpr> = BTreeSet::new();
        let mut stack = vec![ty.clone()];
        while let Some(cur) = stack.pop() {
            if seen.contains(&cur) {
                continue;
            }
            if hit(self, &cur) {
                return Walk::Found;
            }
            if seen.len() >= MAX_EXPANDED_TYPES {
                return Walk::Truncated;
            }
            stack.extend(self.contained_types(&cur));
            seen.insert(cur);
        }
        Walk::NotFound
    }

    /// Follows `unit` alias chains to their underlying non-unit base type (cycle-safe).
    #[must_use]
    pub fn peel_units<'a>(&'a self, ty: &'a TypeExpr) -> &'a TypeExpr {
        let mut cur = ty;
        let mut seen = BTreeSet::new();
        while let TypeExpr::Named(n) = cur && seen.insert(n.as_str()) {
            if let Some(u) = self.units.get(n) {
                cur = &u.base;
            } else if let Some(t) = self.type_aliases.get(n) {
                cur = &t.base;
            } else {
                break;
            }
        }
        cur
    }

    /// `ty` is or contains a function type (`Fn`, `FnOnce`, or a generic/record/choice/array
    /// carrying one). Truncated walks conservatively hold a function.
    // @sace-calls walk_types
    #[must_use]
    pub fn holds_fn(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| matches!(cur, TypeExpr::Fn { .. })) != Walk::NotFound
    }

    /// Linear: a `must record` (possibly generic) or a linear opaque type parameter is
    /// reachable. Truncated walks are conservatively linear.
    // @sace-calls walk_types
    pub fn is_must_type(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |table, cur| match cur {
            TypeExpr::Named(n) if is_type_param_name(n) => table.linear_params.contains(n),
            TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => table.records.get(n).is_some_and(|r| r.is_must),
            TypeExpr::Array { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } | TypeExpr::Group(_) => false,
            // Only a single-use `FnOnce` (it captured a `must` value by `take`) must be consumed;
            // an ordinary reusable `Fn` may be dropped or invoked any number of times.
            TypeExpr::Fn { once, .. } => *once,
        }) != Walk::NotFound
    }

    /// Tainted: a `Secret<T>` is reachable. Truncated walks are conservatively tainted.
    // @sace-calls walk_types
    pub fn contains_secret(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| matches!(cur, TypeExpr::Generic { name, .. } if name == "Secret"))
            != Walk::NotFound
    }

    /// An `Own<T>` box is reachable inline (record / choice fields, `Option`, arrays): copying a
    /// value of `ty` deep-clones the box. Truncated walks conservatively hold one.
    // @sace-calls walk_types
    pub(super) fn holds_own_box(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| matches!(cur, TypeExpr::Generic { name, .. } if name == "Own")) != Walk::NotFound
    }

    /// A `Float32` / `Float64` (or a unit over one) is reachable.
    // @sace-calls walk_types
    pub fn contains_float(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| {
            matches!(cur, TypeExpr::Named(n) if types::has_flag(n, types::FLOAT))
        }) != Walk::NotFound
    }

    /// An opaque lowercase type parameter is reachable, including through the parameter and
    /// result types of a function type (`Fn(a) returns b` mentions `a` and `b`). Only this
    /// query looks inside `Fn`: a function value physically holds no values of its signature
    /// types, so linearity, taint and containment stay with its captured environment.
    // @sace-calls walk_types
    pub fn contains_type_param(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| cur.is_type_param() || matches!(cur, TypeExpr::Fn { .. } if cur.has_type_param()))
            != Walk::NotFound
    }

    /// A value of `ty` physically contains a value of the type named `name` (phantom
    /// parameters such as `record Tag<a> { id: Int }` contain no `a`). Truncated walks are
    /// conservatively `false`.
    // @sace-calls walk_types
    pub(super) fn physically_contains(&self, ty: &TypeExpr, name: &str) -> bool {
        self.walk_types(ty, |_, cur| matches!(cur, TypeExpr::Named(n) if n == name)) == Walk::Found
    }

    /// A mutable heap container (`List`, `Map`, `Set`, `Queue`, `Pool` or `Bytes`) is reachable:
    /// a copy of the value shares storage that a container builtin changes in place.
    // @sace-calls walk_types
    pub(super) fn holds_mutable_handle(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |_, cur| match cur {
            TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => types::has_flag(n, types::MUTABLE),
            TypeExpr::Array { .. } | TypeExpr::Fn { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } | TypeExpr::Group(_) => false,
        }) != Walk::NotFound
    }

    /// A shared heap handle (`String`, `Bytes`, a container or `Own<T>`) is reachable, so a
    /// copy of the value aliases the same storage. Truncated walks conservatively hold one.
    // @sace-calls walk_types
    // @sace-calls holds_heap_handle
    pub(super) fn holds_heap_handle(&self, ty: &TypeExpr) -> bool {
        self.walk_types(ty, |table, cur| match cur {
            TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => types::has_flag(n, types::HEAP),
            TypeExpr::Array { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } | TypeExpr::Group(_) => false,
            // A function type exposes only its signature: handles flow through its parameters
            // and result. Captured environments are tracked by `closure_rules` escape checks.
            TypeExpr::Fn { params, ret, .. } => {
                params.iter().any(|p| table.holds_heap_handle(&p.ty)) || table.holds_heap_handle(ret)
            }
        }) != Walk::NotFound
    }

    /// A borrowed `Slice<T>` or `StrSlice` occurs anywhere in `ty`.
    #[must_use]
    pub fn contains_slice(ty: &TypeExpr) -> bool {
        match ty {
            TypeExpr::Named(n) => n == "StrSlice",
            TypeExpr::Generic { name, args } => name == "Slice" || args.iter().any(Self::contains_slice),
            TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => Self::contains_slice(elem),
            TypeExpr::Binary { lhs, rhs, .. } => Self::contains_slice(lhs) || Self::contains_slice(rhs),
            TypeExpr::IntLit(_) => false,
            // Only a returned view would outlive the call (and is rejected as ill-formed); a
            // `read` view parameter is fine. A closure that captures a view is rejected at
            // its escape sites by `closure_rules`.
            TypeExpr::Fn { ret, .. } => Self::contains_slice(ret),
        }
    }

    /// Default-deny escape analysis: values of this type may be returned, stored in
    /// records, choices, containers or `Own<T>`, and outlive the borrowed storage they view.
    /// `Slice<T>` and `StrSlice` (and anything containing them) never escape.
    #[must_use]
    pub fn type_may_escape(&self, ty: &TypeExpr) -> bool {
        !Self::contains_slice(ty)
    }
}
