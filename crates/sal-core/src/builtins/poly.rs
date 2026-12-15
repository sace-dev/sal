//! Polymorphic built-ins (`secret`, `own` / `unbox`, the `Option` / `Result` helpers, `hash`
//! and the borrowed `Slice` / `StrSlice` views): their generic signatures, parsed once from SAL
//! source and cached, which ones move their first operand into the result, and which
//! non-runtime builtins store their arguments beyond the call.

use super::lookup_builtin;
use crate::ast::{FnSig, Item};
use std::sync::OnceLock;

/// Signatures of the pure (or `alloc`) polymorphic helpers, in SAL syntax.
const POLY_BUILTINS_SRC: &str = "
extern function secret<a>(value: a) returns Secret<a>
extern function own<a>(value: a) returns Own<a> effects [alloc]
extern function unbox<a>(box: Own<a>) returns a
extern function isSome<a>(opt: Option<a>) returns Bool
extern function isNone<a>(opt: Option<a>) returns Bool
extern function isOk<a, e>(res: Result<a, e>) returns Bool
extern function isErr<a, e>(res: Result<a, e>) returns Bool
extern function unwrapOr<a>(val: Option<a>, default: a) returns a
extern function unwrapOrResult<a, e>(val: Result<a, e>, default: a) returns a
extern function okOr<a, e>(opt: Option<a>, err: e) returns Result<a, e>
extern function withContext<a, e, e2>(res: Result<a, e>, newErr: e2) returns Result<a, e2>
extern function hash<a>(value: a) returns UInt64
extern function asEditSlice<a>(edit arr: Array<a, 1>) returns Slice<a>
extern function subSliceEdit<a>(edit s: Slice<a>, start: Int, stop: Int) returns Slice<a>
extern function sliceSet<a>(edit s: Slice<a>, index: Int, value: a) returns Unit
extern function asSlice<a>(arr: List<a>) returns Slice<a>
extern function subSlice<a>(s: Slice<a>, start: Int, stop: Int) returns Slice<a>
extern function sliceGet<a>(s: Slice<a>, index: Int) returns a
extern function sliceLength<a>(s: Slice<a>) returns Int
extern function asStrSlice(text: String) returns StrSlice
extern function strSubSlice(s: StrSlice, start: Int, stop: Int) returns StrSlice
extern function strSliceByteAt(s: StrSlice, index: Int) returns Int
extern function strSliceLength(s: StrSlice) returns Int
extern function strSliceEquals(a: StrSlice, b: StrSlice) returns Bool
";

/// Every polymorphic helper and borrowed-view builtin name a program may call.
pub const POLY_BUILTINS: [&str; 23] = [
    "secret", "asEditSlice", "subSliceEdit", "sliceSet",
    "own", "unbox", "isSome", "isNone", "isOk", "isErr", "unwrapOr", "okOr", "withContext", "hash",
    "asSlice", "subSlice", "sliceGet", "sliceLength", "asStrSlice", "strSubSlice", "strSliceByteAt",
    "strSliceLength", "strSliceEquals",
];

/// Polymorphic built-ins whose first argument moves into the result (`own(make())`, `secret(take
/// t)`): a linear rvalue there is consumed rather than discarded, and a `take` operand is moved.
pub const RVALUE_SINKS: [&str; 5] = ["secret", "own", "unbox", "okOr", "withContext"];

/// Built-ins outside [`super::BUILTIN_SPECS`] (polymorphic helpers, built-in variant
/// constructors, array intrinsics) whose arguments are stored beyond the call.
pub const STORING_HELPERS: [&str; 6] = ["sliceSet", "own", "Some", "Ok", "Err", "arraySet"];

static POLY_SIGS: OnceLock<Vec<FnSig>> = OnceLock::new();

/// [`POLY_BUILTINS_SRC`] parsed on first use.
fn poly_sigs() -> &'static [FnSig] {
    POLY_SIGS.get_or_init(|| {
        let items = crate::parser::parse_module(POLY_BUILTINS_SRC).map(|m| m.items).unwrap_or_default();
        items.into_iter().filter_map(|item| if let Item::ExternFn(sig) = item { Some(sig) } else { None }).collect()
    })
}

// @sace-calls poly_sigs
/// The generic signature of a polymorphic built-in (`unwrapOrResult` is the `Result`
/// overload of `unwrapOr`).
#[must_use]
pub fn parsed_sig(name: &str) -> Option<FnSig> {
    if !POLY_BUILTINS.contains(&name) && name != "unwrapOrResult" {
        return None;
    }
    poly_sigs().iter().find(|sig| sig.name == name).cloned()
}

/// `name` is a polymorphic built-in whose first operand moves into the result.
#[must_use]
pub fn is_rvalue_sink(name: &str) -> bool {
    RVALUE_SINKS.contains(&name)
}

/// A call of built-in `callee` stores (some of) its arguments beyond the call: a container write
/// of [`super::BUILTIN_SPECS`] or one of [`STORING_HELPERS`].
#[must_use]
pub fn stores_args(callee: &str) -> bool {
    lookup_builtin(callee).is_some_and(|spec| spec.stores_arg_mask != 0) || STORING_HELPERS.contains(&callee)
}

#[cfg(test)]
mod tests {
    use super::{POLY_BUILTINS, RVALUE_SINKS, parsed_sig, stores_args};

    #[test]
    fn every_poly_builtin_has_one_cached_signature() {
        for name in POLY_BUILTINS.iter().chain(&["unwrapOrResult"]) {
            assert_eq!(parsed_sig(name).map(|s| s.name), Some((*name).to_string()));
        }
        assert!(RVALUE_SINKS.iter().all(|n| POLY_BUILTINS.contains(n)));
        assert!(parsed_sig("listPush").is_none());
        assert!(stores_args("mapSet") && stores_args("poolSet") && !stores_args("mapInsert") && !stores_args("listGet"));
    }
}
