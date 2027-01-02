//! `BUILTIN_TYPES`: the single table of built-in SAL type names, their generic arity, their
//! handle / container classification, and the container slot leaf they form
//! ([`super::slot_rules::SlotLeaf`]). The checker (declarations, generics, name resolution,
//! type properties, well-formedness), contract fingerprints and `SAL-MIR` consult it instead of
//! keeping their own name lists.

use super::ContainerRole;
use super::slot_rules::SlotLeaf;
use crate::ast::TypeExpr;

/// Generic arity of a built-in type name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Arity {
    /// Not a generic type constructor (`Int`, `String`, `Fn`).
    Plain,
    /// A generic constructor taking exactly this many type arguments.
    Fixed(usize),
    /// A generic constructor with a historical permissive spelling (`Array<T, N>`, `Bytes<..>`).
    Permissive,
}

/// Scalar value type (one machine value, no type arguments).
pub const SCALAR: u16 = 1;

/// Stores its arguments behind a heap indirection (breaks a recursive type's value cycle).
pub const INDIRECTION: u16 = 1 << 1;

/// A shared heap handle: copying the value aliases the same storage.
pub const HEAP: u16 = 1 << 2;

/// A mutable heap handle a builtin changes in place.
pub const MUTABLE: u16 = 1 << 3;

/// A copy-on-write container a container slot owns as a child handle.
pub const COW_CHILD: u16 = 1 << 4;

/// A typed runtime container (`List`, `Map`, `Set`, `Queue`, `Pool`, `Id`).
pub const CONTAINER: u16 = 1 << 5;

/// A borrowed view (`Slice`, `StrSlice`) that never escapes its owner.
pub const VIEW: u16 = 1 << 6;

/// A binary floating-point type.
pub const FLOAT: u16 = 1 << 7;

/// A primitive numeric type (`Int*`, `UInt*`, `Float*`, `Decimal`).
pub const NUMERIC: u16 = 1 << 8;

/// A non-`Decimal`, non-`Unit` scalar viewable through a C11 / WASM `Slice<T>`.
pub const VIEW_SCALAR: u16 = 1 << 9;

/// One built-in type name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinType {
    pub name: &'static str,
    pub arity: Arity,
    pub flags: u16,
    /// What a value of this type is inside a container slot.
    pub slot: SlotLeaf,
}

const fn t(name: &'static str, arity: Arity, flags: u16, slot: SlotLeaf) -> BuiltinType {
    BuiltinType { name, arity, flags, slot }
}

const P: Arity = Arity::Plain;
const ONE: Arity = Arity::Fixed(1);
const TWO: Arity = Arity::Fixed(2);
const KEY: SlotLeaf = SlotLeaf::KeyWord;
const VAL: SlotLeaf = SlotLeaf::Value;
const AGG: SlotLeaf = SlotLeaf::Aggregate;
const INT_F: u16 = SCALAR | NUMERIC | VIEW_SCALAR;
const FLT_F: u16 = SCALAR | FLOAT | NUMERIC | VIEW_SCALAR;

/// Every built-in type name.
pub const BUILTIN_TYPES: &[BuiltinType] = &[
    t("Int", P, INT_F, KEY), t("Int8", P, INT_F, KEY), t("Int16", P, INT_F, KEY), t("Int32", P, INT_F, KEY),
    t("Int64", P, INT_F, KEY), t("Int128", P, INT_F, KEY), t("UInt8", P, INT_F, KEY), t("UInt16", P, INT_F, KEY),
    t("UInt32", P, INT_F, KEY), t("UInt64", P, INT_F, KEY), t("UInt128", P, INT_F, KEY),
    t("Float", P, FLT_F, VAL), t("Float32", P, FLT_F, VAL), t("Float64", P, FLT_F, VAL),
    t("FiniteFloat32", P, FLT_F, VAL), t("FiniteFloat64", P, FLT_F, VAL),
    t("Decimal", P, SCALAR | NUMERIC, SlotLeaf::Decimal), t("Bool", P, SCALAR | VIEW_SCALAR, KEY), t("Unit", P, SCALAR, VAL),
    t("String", P, SCALAR | HEAP, VAL), t("Bytes", Arity::Permissive, SCALAR | HEAP | MUTABLE, SlotLeaf::Opaque),
    t("StrSlice", P, SCALAR | VIEW, SlotLeaf::View),
    t("Option", ONE, 0, AGG), t("Result", TWO, 0, AGG), t("Secret", ONE, 0, AGG), t("Array", Arity::Permissive, 0, AGG),
    t("List", ONE, INDIRECTION | HEAP | MUTABLE | COW_CHILD | CONTAINER, SlotLeaf::CowChild),
    t("Map", TWO, INDIRECTION | HEAP | MUTABLE | COW_CHILD | CONTAINER, SlotLeaf::CowChild),
    t("Set", ONE, INDIRECTION | HEAP | MUTABLE | COW_CHILD | CONTAINER, SlotLeaf::CowChild),
    t("Queue", ONE, INDIRECTION | HEAP | MUTABLE | COW_CHILD | CONTAINER, SlotLeaf::CowChild),
    t("Pool", ONE, INDIRECTION | HEAP | MUTABLE | CONTAINER, SlotLeaf::Opaque),
    t("Id", ONE, INDIRECTION | CONTAINER, SlotLeaf::PoolId),
    t("Own", ONE, INDIRECTION | HEAP, SlotLeaf::Own),
    t("Slice", ONE, INDIRECTION | VIEW, SlotLeaf::View),
    t("Fn", P, 0, VAL), t("FnOnce", P, 0, VAL),
];

/// The built-in type named `name`.
#[must_use]
pub fn builtin_type(name: &str) -> Option<&'static BuiltinType> {
    BUILTIN_TYPES.iter().find(|t| t.name == name)
}

/// `name` is a built-in type name (a top-level declaration may not reuse it).
#[must_use]
pub fn is_builtin_type_name(name: &str) -> bool {
    builtin_type(name).is_some()
}

/// `name` is a built-in type with every bit of `flag` set.
#[must_use]
pub fn has_flag(name: &str, flag: u16) -> bool {
    builtin_type(name).is_some_and(|t| t.flags & flag == flag)
}

/// Arity of a built-in generic type constructor (`None` inside: permissive); `None` for every
/// other name.
#[must_use]
pub fn generic_arity(name: &str) -> Option<Option<usize>> {
    match builtin_type(name)?.arity {
        Arity::Plain => None,
        Arity::Fixed(n) => Some(Some(n)),
        Arity::Permissive => Some(None),
    }
}

/// `name` is a built-in generic type constructor (never rewritten into a user namespace).
#[must_use]
pub fn is_builtin_generic(name: &str) -> bool {
    generic_arity(name).is_some()
}

/// The container slot leaf of built-in type `name` (`None` for every other name).
#[must_use]
pub fn slot_leaf(name: &str) -> Option<SlotLeaf> {
    builtin_type(name).map(|t| t.slot)
}

/// The type container role `role` denotes for typed container `container` (`Map<K, V>`: `K` the
/// key, `E` the value; one-argument families: both the element); an untyped container is `Int`.
#[must_use]
pub fn container_role_type(role: ContainerRole, container: &TypeExpr) -> TypeExpr {
    let args = match container {
        TypeExpr::Generic { args, .. } => args.as_slice(),
        _ => &[],
    };
    let (key, elem) = match args {
        [k, v] => (k.clone(), v.clone()),
        [t] => (t.clone(), t.clone()),
        _ => (TypeExpr::named("Int"), TypeExpr::named("Int")),
    };
    match role {
        ContainerRole::C => container.clone(),
        ContainerRole::E => elem,
        ContainerRole::K => key,
        ContainerRole::I => TypeExpr::named("Int"),
        ContainerRole::B => TypeExpr::named("Bool"),
        ContainerRole::Id => TypeExpr::Generic { name: "Id".to_string(), args: vec![elem] },
    }
}

#[cfg(test)]
mod tests {
    use super::{BUILTIN_TYPES, CONTAINER, COW_CHILD, NUMERIC, VIEW_SCALAR, has_flag, is_builtin_generic};
    use crate::builtins::ContainerFamily;

    #[test]
    fn names_are_unique_and_container_flags_match_the_families() {
        let mut names: Vec<&str> = BUILTIN_TYPES.iter().map(|t| t.name).collect();
        names.sort_unstable();
        names.dedup();
        assert_eq!(names.len(), BUILTIN_TYPES.len());
        for family in ContainerFamily::ALL {
            assert!(has_flag(family.name(), CONTAINER) && is_builtin_generic(family.name()), "{family:?}");
            assert_eq!(has_flag(family.name(), COW_CHILD), family.is_cow(), "{family:?}");
        }
        assert!(is_builtin_generic("Own") && is_builtin_generic("Slice") && !is_builtin_generic("Fn"));
        assert!(has_flag("Decimal", NUMERIC) && !has_flag("Decimal", VIEW_SCALAR));
        assert!(has_flag("Bool", VIEW_SCALAR) && !has_flag("Bool", NUMERIC));
    }
}
