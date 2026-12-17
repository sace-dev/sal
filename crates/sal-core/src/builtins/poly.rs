//! Polymorphic built-ins (`secret`, `own` / `unbox`, the `Option` / `Result` helpers, `hash`
//! and the borrowed `Slice` / `StrSlice` views) plus the core language intrinsics
//! (`CORE_INTRINSICS`): one declarative table (`POLY_SPECS`) drives generic signatures,
//! rvalue-sink / storing-arg rules, dropped-`must` checks, and target capability lowering.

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

/// Target capability needed to lower a monomorphized polymorphic built-in.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PolyTargetCap {
    Secret,
    PayloadChoice,
    Hash,
    Slice,
    Heap,
    /// `Own<T>` boxes ([`crate::targets::TargetProfile::own`]).
    Own,
}

/// Declarative metadata for one polymorphic built-in (including the `unwrapOrResult` overload).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolyBuiltinSpec {
    pub name: &'static str,
    pub rvalue_sink: bool,
    pub stores_args: bool,
    /// Type parameters whose values may be dropped on the untaken branch (forbids `must` types).
    pub dropped_must: &'static [&'static str],
    pub target_cap: PolyTargetCap,
}

const fn p(
    name: &'static str,
    rvalue_sink: bool,
    stores_args: bool,
    dropped_must: &'static [&'static str],
    target_cap: PolyTargetCap,
) -> PolyBuiltinSpec {
    PolyBuiltinSpec { name, rvalue_sink, stores_args, dropped_must, target_cap }
}

use PolyTargetCap::{Hash, Heap, PayloadChoice, Secret, Slice};

/// Single table of every polymorphic built-in and its checker/target semantics.
pub const POLY_SPECS: &[PolyBuiltinSpec] = &[
    p("secret", true, false, &[], Secret),
    p("own", true, true, &[], PolyTargetCap::Own),
    p("unbox", true, false, &[], PolyTargetCap::Own),
    p("isSome", false, false, &[], PayloadChoice),
    p("isNone", false, false, &[], PayloadChoice),
    p("isOk", false, false, &[], PayloadChoice),
    p("isErr", false, false, &[], PayloadChoice),
    p("unwrapOr", false, false, &["a"], PayloadChoice),
    p("unwrapOrResult", false, false, &["a", "e"], PayloadChoice),
    p("okOr", true, false, &["e"], PayloadChoice),
    p("withContext", true, false, &["e", "e2"], PayloadChoice),
    p("hash", false, false, &[], Hash),
    p("asEditSlice", false, false, &[], Slice),
    p("subSliceEdit", false, false, &[], Slice),
    p("sliceSet", false, true, &[], Slice),
    p("asSlice", false, false, &[], Slice),
    p("subSlice", false, false, &[], Slice),
    p("sliceGet", false, false, &[], Slice),
    p("sliceLength", false, false, &[], Slice),
    p("asStrSlice", false, false, &[], Heap),
    p("strSubSlice", false, false, &[], Heap),
    p("strSliceByteAt", false, false, &[], Heap),
    p("strSliceLength", false, false, &[], Heap),
    p("strSliceEquals", false, false, &[], Heap),
];

/// Every polymorphic helper and borrowed-view builtin name a program may call.
pub const POLY_BUILTINS: [&str; 23] = [
    "secret", "asEditSlice", "subSliceEdit", "sliceSet",
    "own", "unbox", "isSome", "isNone", "isOk", "isErr", "unwrapOr", "okOr", "withContext", "hash",
    "asSlice", "subSlice", "sliceGet", "sliceLength", "asStrSlice", "strSubSlice", "strSliceByteAt",
    "strSliceLength", "strSliceEquals",
];

/// Phase 1.1.1 bit, extremum, fixed-array and assertion intrinsics that every backend lowers.
pub const CORE_INTRINSICS: [&str; 15] = [
    "rotateLeft", "rotateRight", "min", "max", "wrappingAdd", "wrappingSub", "wrappingMul",
    "popCount", "leadingZeros", "trailingZeros", "arrayGet", "arraySet", "arrayLength",
    "assert", "assertEq",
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

/// Declarative spec for polymorphic built-in `name` (including `unwrapOrResult`).
#[must_use]
pub fn poly_spec(name: &str) -> Option<&'static PolyBuiltinSpec> {
    POLY_SPECS.iter().find(|s| s.name == name)
}

// @sace-calls poly_sigs
/// The generic signature of a polymorphic built-in (`unwrapOrResult` is the `Result`
/// overload of `unwrapOr`).
#[must_use]
pub fn parsed_sig(name: &str) -> Option<FnSig> {
    poly_spec(name)?;
    poly_sigs().iter().find(|sig| sig.name == name).cloned()
}

/// `name` is a polymorphic built-in whose first operand moves into the result.
#[must_use]
pub fn is_rvalue_sink(name: &str) -> bool {
    poly_spec(name).is_some_and(|s| s.rvalue_sink)
}

/// A call of built-in `callee` stores (some of) its arguments beyond the call: a container write
/// of [`super::BUILTIN_SPECS`], a storing polymorphic built-in, or a built-in variant/array write.
#[must_use]
pub fn stores_args(callee: &str) -> bool {
    lookup_builtin(callee).is_some_and(|spec| spec.stores_arg_mask != 0)
        || poly_spec(callee).is_some_and(|s| s.stores_args)
        || STORING_HELPERS.contains(&callee)
}

#[cfg(test)]
mod tests {
    use super::{POLY_BUILTINS, POLY_SPECS, RVALUE_SINKS, STORING_HELPERS, is_rvalue_sink, parsed_sig, poly_spec, stores_args};

    #[test]
    fn every_poly_builtin_has_one_cached_signature() {
        assert_eq!(POLY_SPECS.len(), POLY_BUILTINS.len() + 1);
        for name in POLY_BUILTINS.iter().chain(&["unwrapOrResult"]) {
            assert_eq!(parsed_sig(name).map(|s| s.name), Some((*name).to_string()));
            assert!(poly_spec(name).is_some(), "{name}");
        }
        assert!(RVALUE_SINKS.iter().all(|n| POLY_BUILTINS.contains(n) && is_rvalue_sink(n)));
        assert_eq!(POLY_SPECS.iter().filter(|s| s.rvalue_sink).count(), RVALUE_SINKS.len());
        assert!(STORING_HELPERS.iter().all(|n| stores_args(n)));
        assert!(stores_args("listPush") && stores_args("own") && !stores_args("listLength"));
    }
}
