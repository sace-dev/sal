//! `FIR` 3.2 handle-aliasing regressions from the Neon re-check of Wave 3B-Seq: each repro is a
//! false claim about a `Bytes` / `List` handle that the runtime shares with another binding (a
//! stale constructor part, two handles inside one aggregate, a `take`n handle a caller copy still
//! reads), so `FIR` must fail closed on it; a read-only aggregate helper keeps lowering, and the
//! checker itself keeps `read` handle parameters immutable.

mod common;

use common::{check_sal, parse_sal};
use sal_mir::fir::{FirError, lower_fir_fn, lower_module_to_fir, print_fir_fn};
use sal_mir::spec::lower_module_to_spec_mir;

/// P0-2: a later constructor field / array element updates a local an earlier part copied.
const STALE_PARTS: &str = r"
record Pair
  xs: List<Int>
  n: Int
end

choice Both
  Has(xs: List<Int>, n: Int)
  Nothing
end

function pairLen(p: Pair) returns Int
 return listLength(p.xs)
end

function firstLen(a: Array<Bytes, 2>) returns Int
 return bytesLength(a[0])
end

function mkBytes(n: Int) returns Bytes effects [alloc]
 var out = bytesNew()
 if n > 0
   bytesPush(out, 1)
 end
 return out
end

function staleRecordField() returns Int effects [alloc]
 ensures result == 0
 var xs: List<Int> = listNew()
 return listLength(Pair(xs: xs, n: listPush(xs, 42)).xs)
end

function staleRecordReturn() returns Pair effects [alloc]
 ensures listLength(result.xs) == 0
 var xs: List<Int> = listNew()
 return Pair(xs: xs, n: listPush(xs, 42))
end

function staleVariantReturn() returns Both effects [alloc]
 var xs: List<Int> = listNew()
 return Has(xs: xs, n: listPush(xs, 42))
end

function staleCallRecordArg() returns Int effects [alloc]
 ensures result == 0
 var xs: List<Int> = listNew()
 return pairLen(Pair(xs: xs, n: listPush(xs, 42)))
end

function staleArrayLit() returns Int effects [alloc]
 ensures result == 0
 var b = bytesNew()
 return firstLen([b, mkBytes(bytesPush(b, 1))])
end
";

/// P0-3 / P0-4: an aggregate holding two handles may hold one handle twice.
const MULTI_HANDLE: &str = r"
record BytesPair
  a: Bytes
  b: Bytes
end

function pushOneByte(edit b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) < 1000
 return bytesPush(b, 1)
end

function mutateSinglePair(edit p: BytesPair) returns Int effects [alloc]
 requires bytesLength(p.a) < 1000 and bytesLength(p.b) == 0
 ensures result == 0
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end

function aliasPairFields(edit p: BytesPair) returns Int effects [alloc]
 p.a = p.b
 return 0
end

function unsoundPairAlias() returns Int effects [alloc]
 ensures result == 0
 var p = BytesPair(a: bytesNew(), b: bytesNew())
 aliasPairFields(edit p)
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end

function makeAliasedPair() returns BytesPair effects [alloc]
 var x = bytesNew()
 return BytesPair(a: x, b: x)
end

function unsoundFreshPair() returns Int effects [alloc]
 ensures result == 0
 var p = makeAliasedPair()
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end
";

/// Bypass 4: a `take` parameter is writable, so the callee updates the moved handle in place
/// while a caller copy (or the caller's `old(b)` snapshot) still reads it.
const TAKE_MUTATOR: &str = r"
function sneakyTakeMutator(take b: Bytes) returns Int effects [alloc]
 bytesPush(b, 7)
 return 0
end

function callerTakeDirect() returns Int effects [alloc]
 ensures result == 0
 var b = bytesNew()
 let c = b
 sneakyTakeMutator(take b)
 return bytesLength(c)
end

function callerTakeDirectOld(take b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures bytesLength(old(b)) == 0
 return sneakyTakeMutator(take b)
end

function sneakyWhileTakeLocal(n: Int) returns Int effects [alloc]
 requires n >= 0 and n <= 100
 ensures result == 0
 var b = bytesNew()
 let c = b
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   k = k + 1
   sneakyTakeMutator(take b)
   return bytesLength(c)
 end
 return bytesLength(c)
end
";

/// Wave 3B-Seq #1: `arraySet(edit a, 0, b)` copies `b`'s handle into `a`, so an in-place update
/// through `a` also changes `b` (a later `bytesLength(b)` is 1, not 0).
const ARRAY_SET_TARGET: &str = r"
function pushFirst(edit a: Array<Bytes, 1>) returns Int effects [alloc]
 requires bytesLength(a[0]) < 1000
 return bytesPush(a[0], 1)
end

function staleArraySetTarget() returns Int effects [alloc]
 ensures result == 0
 var b = bytesNew()
 var a: Array<Bytes, 1> = [bytesNew()]
 arraySet(edit a, 0, b)
 pushFirst(edit a)
 return bytesLength(b)
end
";

/// P0 (Neon Wave 3B-Seq / 5A): `FIR` (`SeqEq`), Lean (`decide (a = b)`) and Quint (`==`) read a
/// `__sal_eq_*` call as mono's derived structural equality, so a user function spelled like one
/// would "prove" `ensures result` for a body returning `false`.
const USER_EQ_HELPERS: [&str; 2] = [
    "function __sal_eq_evil(a: Int, b: Int) returns Bool\n  return false\nend\nfunction useEvil(x: Int) returns Bool\n  ensures result\n  return __sal_eq_evil(x, x)\nend\n",
    "function __sal_eq_Bytes(a: Bytes, b: Bytes) returns Bool\n  return false\nend\nfunction sameBytes(b: Bytes) returns Bool\n  ensures result\n  return __sal_eq_Bytes(b, b)\nend\n",
];

/// What the fixes must keep: a pure `read` helper over a two-handle record and its caller.
const READ_PAIR: &str = r"
record BytesPair
  a: Bytes
  b: Bytes
end

function readPairLen(p: BytesPair) returns Int
 ensures result == bytesLength(p.a)
 return bytesLength(p.a)
end

function useReadPair() returns Int effects [alloc]
 ensures result == 0
 var p = BytesPair(a: bytesNew(), b: bytesNew())
 return readPairLen(p)
end
";

fn unsupported(src: &str, names: &[&str]) {
    let module = check_sal(src);
    let spec = lower_module_to_spec_mir(&module, None).expect("spec");
    for name in names {
        let err = lower_fir_fn(&spec, name).expect_err("must fail closed");
        assert!(matches!(&err, FirError::Unsupported { fn_name, .. } if fn_name == name), "{name}: {err}");
    }
    assert!(lower_module_to_fir(&module, None).is_err(), "the module fails closed as a whole");
}

#[test]
fn stale_constructor_and_array_parts_fail_closed() {
    unsupported(STALE_PARTS, &["staleRecordField", "staleRecordReturn", "staleVariantReturn", "staleCallRecordArg", "staleArrayLit"]);
}

#[test]
fn aggregates_holding_two_handles_are_shared() {
    unsupported(MULTI_HANDLE, &["mutateSinglePair", "unsoundPairAlias", "unsoundFreshPair"]);
}

#[test]
fn taking_a_mutable_handle_fails_closed() {
    unsupported(TAKE_MUTATOR, &["callerTakeDirect", "callerTakeDirectOld", "sneakyWhileTakeLocal"]);
}

#[test]
fn array_set_target_shares_the_stored_handle() {
    unsupported(ARRAY_SET_TARGET, &["staleArraySetTarget"]);
}

#[test]
fn user_sal_eq_functions_never_reach_fir() {
    for src in USER_EQ_HELPERS {
        let err = lower_module_to_spec_mir(&check_sal(src), None).expect_err("a user `__sal_eq_*` is never trusted as `==`");
        assert!(err.to_string().contains("`__sal_eq_*`"), "{err}");
        assert!(lower_module_to_fir(&check_sal(src), None).is_err(), "{src}");
    }
    let other = "function __sal_helper(a: Int) returns Int\n  return a\nend\nfunction viaHelper(x: Int) returns Int\n  return __sal_helper(x)\nend\n";
    let m = lower_module_to_fir(&check_sal(other), None).unwrap_or_else(|e| panic!("FIR: {e}"));
    assert!(m.function("viaHelper").is_some(), "other user `__sal_*` names keep lowering");
}

#[test]
fn read_only_aggregate_helpers_still_lower() {
    let m = lower_module_to_fir(&check_sal(READ_PAIR), None).unwrap_or_else(|e| panic!("FIR: {e}"));
    let read = print_fir_fn(&m, m.function("readPairLen").expect("readPairLen"));
    assert!(read.contains("seqlen"), "{read}");
    assert!(m.function("useReadPair").is_some(), "a `read` argument holding two handles is not an update");
}

/// `sal-core` keeps a `read` handle parameter (and every copy of it) immutable, so `FIR` may
/// treat `read` sequence arguments as unchanged by the callee.
#[test]
fn checker_rejects_read_parameter_mutators() {
    let src = r"
record Buf
  items: Bytes
  count: Int
end

function sneakyReadMutator(b: Bytes) returns Int effects [alloc]
 bytesPush(b, 7)
 return bytesLength(b)
end

function sneakyReadCopy(b: Bytes) returns Int effects [alloc]
 var c = b
 bytesPush(c, 7)
 return bytesLength(b)
end

function sneakyReadField(r: Buf) returns Int effects [alloc]
 var q = r
 bytesPush(q.items, 7)
 return bytesLength(r.items)
end

function sneakyReadList(xs: List<Int>) returns Int effects [alloc]
 listPush(xs, 1)
 return listLength(xs)
end
";
    let errors = sal_core::check_module(&parse_sal(src)).expect_err("read handles are read-only").diagnostics;
    for name in ["sneakyReadMutator", "sneakyReadCopy", "sneakyReadField", "sneakyReadList"] {
        assert!(errors.iter().any(|d| format!("{d:?}").contains(name) && format!("{d:?}").contains("read-only")), "{name}: {errors:#?}");
    }
}
