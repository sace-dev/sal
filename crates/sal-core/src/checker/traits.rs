//! Structural `Eq` (`==` / `!=`), `Ord` (`<` `<=` `>` `>=`) and `Hash` (`hash(x)`) derived
//! from a type's shape.
//!
//! `Eq` holds for scalars, `String`, `Bytes`, `Decimal`, `StrSlice`, units, arrays and
//! concrete records, choices, `Option`, `Result` and `Own`. `Ord` is lexicographic over the
//! same shapes (choice variants in declaration order, then payload fields; `None < Some`,
//! `Ok < Err`); a float is ordered only as a top-level scalar, since NaN breaks a total
//! order inside aggregates. `Hash` is `Eq` without any float. Every trait rejects `Secret`
//! (constant-time boundary), linear `must` values, opaque type parameters and function types.
//! An `Id<T>` pool handle is an opaque token: it has `Eq` whatever `T` holds.

use super::SymbolTable;
use crate::ast::TypeExpr;
use std::collections::BTreeSet;

/// A structural trait an operator or built-in needs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuralTrait {
    Eq,
    Ord,
    Hash,
}

impl StructuralTrait {
    const fn label(self) -> &'static str {
        match self {
            Self::Eq => "equality (`==`)",
            Self::Ord => "ordering (`<`)",
            Self::Hash => "`hash`",
        }
    }
}

/// Upper bound on distinct component types inspected for one structural-trait query.
const MAX_TRAIT_TYPES: usize = 1024;

fn is_float(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if matches!(n.as_str(), "Float" | "Float32" | "Float64"))
}

impl SymbolTable {
    /// The reason a reachable component type `cur` lacks `tr`, if it does.
    // @sace-calls label
    fn component_violation(&self, cur: &TypeExpr, tr: StructuralTrait) -> Option<String> {
        match cur {
            TypeExpr::Named(n) if cur.is_type_param() => {
                Some(format!("opaque type parameter `{n}` has no structural {}", tr.label()))
            }
            TypeExpr::Named(n) if is_float(cur) && tr != StructuralTrait::Eq => Some(match tr {
                StructuralTrait::Hash => format!("`{n}` is not hashable (NaN and `-0.0` break hash consistency)"),
                _ => format!("`{n}` inside an aggregate has no total order (NaN)"),
            }),
            TypeExpr::Named(n) if n == "StrSlice" && tr == StructuralTrait::Ord => {
                Some("`StrSlice` has no structural ordering; compare with `strSliceEquals`".to_string())
            }
            TypeExpr::Named(n) if self.interfaces.contains_key(n) => {
                Some(format!("interface `{n}` has no structural {}", tr.label()))
            }
            TypeExpr::Generic { name, .. } => match name.as_str() {
                "Secret" => Some(format!("secret-containing values have no structural {}", tr.label())),
                "List" | "Map" | "Set" | "Queue" | "Pool" | "Slice" => {
                    Some(format!("`{cur}` has no structural {}", tr.label()))
                }
                "Id" if tr != StructuralTrait::Eq => Some(format!("`{cur}` has no structural {}", tr.label())),
                _ => None,
            },
            // Function values compare by identity at best; a closure environment has no
            // structural equality, order or hash (so no `Map<Fn, V>` / `Set<Fn>` keys either).
            TypeExpr::Fn { .. } => Some(format!("function type `{cur}` has no structural {}", tr.label())),
            _ => None,
        }
    }

    /// Why values of `ty` have no structural `tr`, or `None` when they do.
    // @sace-calls component_violation
    // @sace-calls contained_types
    #[must_use]
    // @sace-calls label
    pub fn structural_trait_violation(&self, ty: &TypeExpr, tr: StructuralTrait) -> Option<String> {
        if self.contains_secret(ty) {
            return Some(format!("secret-containing values have no structural {}", tr.label()));
        }
        if self.is_must_type(ty) {
            return Some(format!("linear `must` values have no structural {}", tr.label()));
        }
        // A bare float (or a unit over one) keeps IEEE scalar `==` / `<`.
        // Cyclic units (`unit A: A`) are rejected at their declaration; stop on a revisit.
        let mut top = ty.clone();
        let mut visited: BTreeSet<String> = BTreeSet::new();
        while let TypeExpr::Named(n) = &top
            && visited.insert(n.clone())
            && let Some(u) = self.units.get(n)
        {
            top = u.base.clone();
        }
        if is_float(&top) && tr != StructuralTrait::Hash {
            return None;
        }
        let mut seen: BTreeSet<TypeExpr> = BTreeSet::new();
        let mut stack = vec![ty.clone()];
        while let Some(cur) = stack.pop() {
            if seen.contains(&cur) {
                continue;
            }
            if let Some(why) = self.component_violation(&cur, tr) {
                return Some(why);
            }
            if seen.len() >= MAX_TRAIT_TYPES {
                return Some(format!("`{ty}` is too deeply nested for a structural {}", tr.label()));
            }
            // An `Id<T>` is an opaque pool token: it compares by token, never through `T`.
            if !matches!(&cur, TypeExpr::Generic { name, .. } if name == "Id") {
                stack.extend(self.contained_types(&cur));
            }
            seen.insert(cur);
        }
        None
    }
}
