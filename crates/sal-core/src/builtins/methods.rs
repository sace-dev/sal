//! Single source of truth for built-in type method syntax and type-namespace UFCS naming.
//!
//! SAL uses full English words with zero cryptic abbreviations (`length`, `toBytes`, `subSlice`).
//! Shared by `sal-core` (type/effect/taint/target checking) and `sal-mir` (monomorphization),
//! so every backend receives canonical `Expr::Call` nodes automatically.

use super::lookup_builtin;
use super::poly::parsed_sig;
use super::types::container_role_type;
use crate::ast::TypeExpr;

/// Maps `(receiver_type, method_name)` to its canonical built-in callee name.
#[must_use]
pub fn lookup_builtin_method(receiver_ty: &TypeExpr, method: &str) -> Option<&'static str> {
    match receiver_ty {
        TypeExpr::Generic { name, .. } => match (name.as_str(), method) {
            ("List", "length") => Some("listLength"),
            ("List", "push") => Some("listPush"),
            ("List", "get") => Some("listGet"),
            ("List", "set") => Some("listSet"),
            ("List", "slice" | "asSlice") => Some("asSlice"),
            ("List", "clone") => Some("listClone"),
            ("List", "drop") => Some("listDrop"),

            ("Map", "length") => Some("mapLength"),
            ("Map", "get") => Some("mapGet"),
            ("Map", "set") => Some("mapSet"),
            ("Map", "remove") => Some("mapRemove"),
            ("Map", "contains") => Some("mapHas"),
            ("Map", "keyAt") => Some("mapKeyAt"),
            ("Map", "valueAt") => Some("mapValAt"),
            ("Map", "clone") => Some("mapClone"),
            ("Map", "drop") => Some("mapDrop"),

            ("Set", "length") => Some("setLength"),
            ("Set", "insert") => Some("setInsert"),
            ("Set", "remove") => Some("setRemove"),
            ("Set", "contains") => Some("setContains"),
            ("Set", "getAt") => Some("setGetAt"),
            ("Set", "clone") => Some("setClone"),
            ("Set", "drop") => Some("setDrop"),

            ("Queue", "length") => Some("queueLength"),
            ("Queue", "push") => Some("queuePush"),
            ("Queue", "pop") => Some("queuePop"),
            ("Queue", "peek") => Some("queuePeek"),
            ("Queue", "clone") => Some("queueClone"),
            ("Queue", "drop") => Some("queueDrop"),

            ("Pool", "length") => Some("poolLength"),
            ("Pool", "capacity") => Some("poolCapacity"),
            ("Pool", "allocate") => Some("poolAlloc"),
            ("Pool", "get") => Some("poolGet"),
            ("Pool", "set") => Some("poolSet"),
            ("Pool", "free") => Some("poolFree"),
            ("Pool", "isLive") => Some("poolIsLive"),
            ("Pool", "drop") => Some("poolDrop"),

            ("Slice", "length") => Some("sliceLength"),
            ("Slice", "get") => Some("sliceGet"),
            ("Slice", "set") => Some("sliceSet"),
            ("Slice", "slice" | "subSlice") => Some("subSlice"),

            ("Option", "isSome") => Some("isSome"),
            ("Option", "isNone") => Some("isNone"),
            ("Option", "unwrapOr") => Some("unwrapOr"),
            ("Option", "okOr") => Some("okOr"),

            ("Result", "isOk") => Some("isOk"),
            ("Result", "isErr") => Some("isErr"),
            ("Result", "unwrapOr") => Some("unwrapOr"),
            ("Result", "withContext") => Some("withContext"),
            _ => None,
        },
        TypeExpr::Named(name) => match (name.as_str(), method) {
            ("Bytes", "length") => Some("bytesLength"),
            ("Bytes", "push") => Some("bytesPush"),
            ("Bytes", "get") => Some("bytesGet"),
            ("Bytes", "set") => Some("bytesSet"),
            ("Bytes", "slice") => Some("bytesSlice"),
            ("Bytes", "append") => Some("bytesAppend"),
            ("Bytes", "toString") => Some("bytesToString"),
            ("Bytes", "drop") => Some("bytesDrop"),

            ("String", "length") => Some("stringLength"),
            ("String", "byteAt") => Some("stringByteAt"),
            ("String", "equals") => Some("stringEquals"),
            ("String", "slice") => Some("stringSlice"),
            ("String", "concat") => Some("stringConcat"),
            ("String", "toBytes") => Some("bytesFromString"),
            ("String", "asStrSlice") => Some("asStrSlice"),

            ("StrSlice", "length") => Some("strSliceLength"),
            ("StrSlice", "byteAt") => Some("strSliceByteAt"),
            ("StrSlice", "equals") => Some("strSliceEquals"),
            ("StrSlice", "slice" | "subSlice") => Some("strSubSlice"),
            _ => None,
        },
        TypeExpr::Array { .. } => match method {
            "length" => Some("arrayLength"),
            "get" => Some("arrayGet"),
            "set" => Some("arraySet"),
            "slice" | "asSlice" => Some("asSlice"),
            _ => None,
        },
        TypeExpr::Fn { .. } | TypeExpr::IntLit(_) | TypeExpr::Binary { .. } | TypeExpr::Group(_) => None,
    }
}

/// True for built-in methods whose first parameter takes `edit` mode (`arraySet`, `sliceSet`).
#[must_use]
pub fn builtin_method_edits_receiver(builtin: &str) -> bool {
    matches!(builtin, "arraySet" | "sliceSet")
}

/// Canonical UFCS callee name in the defining namespace of `receiver_ty`
/// (e.g. `stdlib::json::JsonDoc` + `"addString"` -> `"stdlib::json::addString"`).
#[must_use]
pub fn ufcs_callee_name(receiver_ty: &TypeExpr, method: &str) -> Option<String> {
    let type_name = match receiver_ty {
        TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => n.as_str(),
        _ => return None,
    };
    Some(match type_name.rsplit_once("::") {
        Some((ns, _)) => format!("{ns}::{method}"),
        None => method.to_string(),
    })
}

/// Best-effort return type of a built-in method call given its receiver type (for chained
/// `value_type` lookups such as `parts.slice().length()` or `values.get(0).length()`).
#[must_use]
pub fn builtin_method_return_type(receiver_ty: &TypeExpr, builtin: &str) -> Option<TypeExpr> {
    if let Some(spec) = lookup_builtin(builtin) {
        if let Some(op) = spec.container {
            return Some(container_role_type(op.ret, receiver_ty));
        }
        return Some(TypeExpr::named(spec.ret));
    }
    match (builtin, receiver_ty) {
        ("arrayLength" | "sliceLength", _) => Some(TypeExpr::named("Int")),
        ("arraySet" | "sliceSet", _) => Some(TypeExpr::unit()),
        ("arrayGet", TypeExpr::Array { elem, .. }) => Some((**elem).clone()),
        ("sliceGet", TypeExpr::Generic { args, .. }) => args.first().cloned(),
        ("asSlice", TypeExpr::Array { elem, .. }) => {
            Some(TypeExpr::Generic { name: "Slice".to_string(), args: vec![(**elem).clone()] })
        }
        ("asSlice", TypeExpr::Generic { args, .. }) => args
            .first()
            .cloned()
            .map(|elem| TypeExpr::Generic { name: "Slice".to_string(), args: vec![elem] }),
        ("subSlice", _) => Some(receiver_ty.clone()),
        ("isSome" | "isNone" | "isOk" | "isErr", _) => Some(TypeExpr::named("Bool")),
        ("unwrapOr", TypeExpr::Generic { args, .. }) => args.first().cloned(),
        _ => parsed_sig(builtin).map(|sig| sig.ret),
    }
}
