//! Type-driven rejections, each read off the [`crate::targets`] capability matrix: named and
//! built-in generic types, `edit` parameter passing, and `Secret<T>` storage a stack-only
//! target (C11) cannot scrub.

use super::lowering::is_view_scalar;
use super::scan::Node;
use super::{CapabilityTier, TargetIncompatibilityReason as Why, TargetProfile};
use crate::ast::{Expr, TypeExpr};
use crate::checker::SymbolTable;
use crate::targets::{SecretSupport, targets_without};
use std::collections::BTreeSet;

// @sace-calls named_heap_backed
/// Whether `ty` (or a type nested in it) holds storage only the SAL heap runtime scrubs:
/// `String` / `Bytes` buffers, `Own` boxes, containers and views. Type parameters, function
/// values and undeclared names fail closed.
fn heap_backed(ty: &TypeExpr, table: &SymbolTable, seen: &mut BTreeSet<String>) -> bool {
    match ty {
        TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => heap_backed(elem, table, seen),
        TypeExpr::IntLit(_) => false,
        TypeExpr::Binary { lhs, rhs, .. } => {
            heap_backed(lhs, table, seen) || heap_backed(rhs, table, seen)
        }
        TypeExpr::Generic { name, args } if matches!(name.as_str(), "Option" | "Result" | "Secret") => {
            args.iter().any(|arg| heap_backed(arg, table, seen))
        }
        TypeExpr::Generic { name, args } => {
            (!table.records.contains_key(name) && !table.choices.contains_key(name))
                || named_heap_backed(name, table, seen)
                || args.iter().any(|arg| heap_backed(arg, table, seen))
        }
        TypeExpr::Named(name) => named_heap_backed(name, table, seen),
        TypeExpr::Fn { .. } => true,
    }
}

// @sace-calls heap_backed
fn named_heap_backed(name: &str, table: &SymbolTable, seen: &mut BTreeSet<String>) -> bool {
    use crate::builtins::types::{self, HEAP, SCALAR, VIEW};
    if types::builtin_type(name).is_some_and(|t| t.flags & SCALAR != 0 && t.flags & (HEAP | VIEW) == 0) {
        return false;
    }
    if !seen.insert(name.to_string()) {
        return false;
    }
    if let Some(unit) = table.units.get(name) {
        return heap_backed(&unit.base, table, seen);
    }
    if let Some(alias) = table.type_aliases.get(name) {
        return heap_backed(&alias.base, table, seen);
    }
    if let Some(record) = table.records.get(name) {
        return record.fields.iter().any(|f| heap_backed(&f.ty, table, seen));
    }
    match table.choices.get(name) {
        Some(choice) => choice.variants.iter().flat_map(|v| &v.fields).any(|f| heap_backed(&f.ty, table, seen)),
        None => true,
    }
}

impl Node {
    // @sace-calls targets_without
    // @sace-calls reject
    /// Reject every target whose profile fails `supported`.
    pub(super) fn reject_unless(&mut self, supported: impl Fn(&TargetProfile) -> bool, reason: &Why) {
        self.reject(&targets_without(supported), reason);
    }

    // @sace-calls raise
    // @sace-calls reject_unless
    pub(super) fn use_named_type(&mut self, name: &str) {
        let named = || name.to_string();
        match name {
            "Bool" | "Unit" | "Float32" | "FiniteFloat32" | "Int32" | "UInt32" => {}
            "Int8" | "Int16" | "UInt8" | "UInt16" => self.reject_unless(|p| p.int8_16, &Why::UsesNarrowScalar(named())),
            "Int" | "Int64" | "UInt64" | "Float" | "Float64" | "FiniteFloat64" => {
                self.raise(CapabilityTier::Core64);
                self.reject_unless(|p| p.scalar64, &Why::Uses64BitScalar(named()));
            }
            "Int128" | "UInt128" => {
                self.raise(CapabilityTier::Core64);
                self.reject_unless(|p| p.int128, &Why::Uses128BitScalar(named()));
            }
            "Decimal" => {
                self.facts.uses_decimal = true;
                self.raise(CapabilityTier::Core64);
                self.reject_unless(|p| p.decimal, &Why::UsesDecimal);
            }
            "String" => {
                self.raise(CapabilityTier::Alloc);
                self.reject_unless(|p| p.string, &Why::UsesHeapType(named()));
            }
            "StrSlice" => self.reject_unless(|p| p.heap, &Why::UsesGenericType(named())),
            "Bytes" => {
                self.raise(CapabilityTier::Alloc);
                self.reject_unless(|p| p.bytes, &Why::UsesHeapType(named()));
            }
            param if crate::ast::is_type_param_name(param) => {}
            user => {
                self.types.insert(user.to_string());
            }
        }
    }

    // @sace-calls is_view_scalar
    // @sace-calls reject_unless
    /// Heap-free built-in generics. Monomorphization lowers `Option` / `Result` to payload
    /// choices; `Slice<T>` is a borrowed view that costs exactly what its element costs (C11
    /// views only non-`Decimal` scalars); `Secret<T>` follows [`SecretSupport`], a stack-only
    /// target's `T` checked by [`Node::check_stack_secrets`]; `Id<T>` needs the heap runtime.
    pub(super) fn use_value_generic(&mut self, name: &str, args: &[TypeExpr]) {
        let reason = Why::UsesGenericType(name.to_string());
        match name {
            "Option" | "Result" => self.reject_unless(|p| p.payload_choice, &reason),
            "Slice" => {
                self.reject_unless(|p| p.slice, &reason);
                if !args.iter().all(is_view_scalar) {
                    self.reject_unless(|p| p.slice_agg, &reason);
                }
            }
            "Secret" => {
                self.reject_unless(|p| p.secret != SecretSupport::None, &reason);
                self.secret_args.extend(args.iter().cloned());
            }
            "Id" => self.reject_unless(|p| p.pool_queue_set, &reason),
            _ => self.reject_unless(|p| p.heap, &reason),
        }
    }

    /// A `secret(value)` call: its `Secret<T>` takes the evident type of `value`; one no
    /// type-free scan can tell fails closed on stack-only targets.
    pub(super) fn use_secret_call(&mut self, value: Option<&Expr>, table: &SymbolTable) {
        let ty = match value {
            Some(Expr::IntLit(..) | Expr::BoolLit(..) | Expr::FloatLit(..)) => Some(TypeExpr::named("Int")),
            Some(value) => self.evident_type(value, table),
            None => None,
        };
        self.secret_args.push(ty.unwrap_or_else(|| TypeExpr::named("String")));
    }

    // @sace-calls heap_backed
    // @sace-calls reject_unless
    /// Rejects stack-only `Secret<T>` targets when some `T` holds heap-runtime storage.
    pub(super) fn check_stack_secrets(&mut self, table: &SymbolTable) {
        let args = std::mem::take(&mut self.secret_args);
        if args.iter().any(|ty| heap_backed(ty, table, &mut BTreeSet::new())) {
            let reason = Why::UsesGenericType("Secret".to_string());
            self.reject_unless(|p| p.secret != SecretSupport::StackOnly, &reason);
        }
    }

    // @sace-calls reject_unless
    /// Records and fixed arrays (`GenericRec<T>` included) are references on every target;
    /// [`crate::targets::EditSupport`] says which targets also pass choices, `Slice<T>` views
    /// and scalars by reference.
    pub(super) fn use_edit_param(&mut self, ty: &TypeExpr, table: &SymbolTable) {
        let name = match ty {
            TypeExpr::Array { .. } => return,
            TypeExpr::Named(name) | TypeExpr::Generic { name, .. } => name.as_str(),
            TypeExpr::Fn { .. }
            | TypeExpr::IntLit(_)
            | TypeExpr::Binary { .. }
            | TypeExpr::Group(_) => "",
        };
        if table.records.contains_key(name) {
            return;
        }
        let reason = Why::UsesScalarEdit;
        if table.choices.contains_key(name) || matches!(name, "Option" | "Result") {
            self.reject_unless(|p| p.edit.choice, &reason);
        } else if name == "Slice" {
            self.reject_unless(|p| p.edit.slice, &reason);
        } else {
            self.reject_unless(|p| p.edit.scalar, &reason);
        }
    }
}
