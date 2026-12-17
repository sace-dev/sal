//! `FIR` 3.2 pure sequences: `Bytes`, `String` and `List<Int | Bool>` lower to value sequences
//! whose length / read / write / push / slice / `==` carry exact checks at the `Runtime` sites
//! `SiteNumbering` assigns; the canonical print (the proof-cache key) spells each sequence type
//! and operation distinctly; and what `FIR` cannot model as a pure value (shared handles, the
//! stale zero handle, nested containers, concatenation / clone / conversions) fails closed.

mod common;

use common::check_sal;
use sal_mir::fir::{FirBind, FirError, FirExpr, FirModule, FirType, SiteKind, lower_fir_fn, lower_module_to_fir, print_fir_fn};
use sal_mir::spec::lower_module_to_spec_mir;

const KERNEL: &str = r#"
function getAt(xs: List<Int>, i: Int) returns Int
 requires i >= 0 and i < listLength(xs)
 return listGet(xs, i)
end

function header(b: Bytes) returns Bytes effects [alloc]
 requires bytesLength(b) >= 2
 return bytesSlice(b, 0, 2)
end

function pair(a: Int, flag: Bool) returns List<Int> effects [alloc]
 var xs: List<Int> = listNew()
 listPush(xs, a)
 listPush(xs, a + 1)
 return xs
end

function flags(flag: Bool) returns List<Bool> effects [alloc]
 var xs: List<Bool> = listNew()
 listPush(xs, flag)
 return xs
end

function patch(edit b: Bytes, i: Int, v: UInt8) returns Bool effects [alloc]
 return bytesSet(b, i, v)
end

function firstByte(s: String) returns Int
 requires stringLength(s) > 0
 return stringByteAt(s, 0)
end

function isNull(s: String) returns Bool
 return s == "null"
end

function sameBytes(a: Bytes, b: Bytes) returns Bool
 return a == b
end
"#;

const SHARED: &str = r"
function aliasList(a: Int) returns Int effects [alloc]
 var xs: List<Int> = listNew()
 listPush(xs, a)
 let ys = xs
 listPush(xs, a)
 return listLength(ys)
end

record Buf
  items: Bytes
  count: Int
end

function recAlias() returns Int effects [alloc]
 var b = bytesNew()
 let r = Buf(items: b, count: 0)
 bytesPush(b, 1)
 return bytesLength(r.items)
end

function grow(edit xs: List<Int>) returns List<Int> effects [alloc]
 listPush(xs, 9)
 return xs
end

function growCaller() returns Int effects [alloc]
 var xs: List<Int> = listNew()
 let ys = grow(edit xs)
 listPush(xs, 3)
 return listLength(ys)
end
";

const CARRIED: &str = r"
function growInBranch(c: Bool) returns Int effects [alloc]
 var xs: List<Int> = listNew()
 if c
   listPush(xs, 1)
 end
 return listLength(xs)
end

function iota(n: Int) returns List<Int> effects [alloc]
 requires n >= 0 and n <= 1000
 var xs: List<Int> = listNew()
 for i in 0..n
   listPush(xs, i)
 end
 return xs
end
";

const UNSUPPORTED: &str = r#"
function joined(a: String, b: String) returns Int effects [alloc]
 return stringLength(stringConcat(a, b))
end

function part(s: String) returns String effects [alloc]
 return stringSlice(s, 0, 1)
end

function fromText(s: String) returns Bytes effects [alloc]
 return bytesFromString(s)
end

function appendAll(edit a: Bytes, b: Bytes) returns Int effects [alloc]
 return bytesAppend(a, b)
end

function nested(xs: List<String>) returns Int
 return listLength(xs)
end
"#;

fn fir(src: &str) -> FirModule {
    lower_module_to_fir(&check_sal(src), None).unwrap_or_else(|e| panic!("FIR: {e}"))
}

fn print_named(m: &FirModule, name: &str) -> String {
    print_fir_fn(m, m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`")))
}

fn kinds(m: &FirModule, name: &str) -> Vec<SiteKind> {
    m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`")).sites.iter().map(|s| s.kind).collect()
}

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
fn sequence_operations_lower_with_exact_checks() {
    let m = fir(KERNEL);
    let get = print_named(&m, "getAt");
    assert!(get.contains("seqindexok") && get.contains("seqget") && get.contains("seqlen"), "{get}");
    let header = print_named(&m, "header");
    assert!(header.contains("seqsliceok") && header.contains("seqslice"), "{header}");
    let pair = print_named(&m, "pair");
    assert!(pair.matches("seqpush").count() == 2, "{pair}");
    assert!(print_named(&m, "patch").contains("seqset"));
    assert!(print_named(&m, "firstByte").contains("seqget"));
    assert!(print_named(&m, "isNull").contains("seqeq") && print_named(&m, "isNull").contains("seqpush"), "a literal is its bytes");
    assert!(print_named(&m, "sameBytes").contains("seqeq"));
    assert!(kinds(&m, "getAt").contains(&SiteKind::Runtime), "a read can trap");
    assert!(kinds(&m, "header").contains(&SiteKind::Runtime), "a slice can trap");
    assert_eq!(print_named(&fir(KERNEL), "pair"), pair, "the print is deterministic");
}

#[test]
fn sequence_types_have_distinct_spellings() {
    let m = fir(KERNEL);
    let types = [
        m.function("getAt").expect("getAt").params[0].bind.ty.clone(),
        m.function("flags").expect("flags").ret.clone(),
        m.function("header").expect("header").params[0].bind.ty.clone(),
        m.function("firstByte").expect("firstByte").params[0].bind.ty.clone(),
    ];
    assert!(matches!(&types[0], FirType::List(e) if matches!(**e, FirType::Int(_))), "{:?}", types[0]);
    assert!(matches!(&types[1], FirType::List(e) if **e == FirType::Bool), "{:?}", types[1]);
    assert_eq!((&types[2], &types[3]), (&FirType::Bytes, &FirType::String));
    let printed: Vec<String> = ["getAt", "flags", "header", "firstByte"].iter().map(|n| print_named(&m, n)).collect();
    assert!(printed[2].contains("Bytes") && printed[3].contains("String"), "{printed:?}");
    assert!(printed[0].contains("(List ") && printed[1].contains("(List Bool)"), "{printed:?}");
    assert!(!printed[2].contains("String") && !printed[3].contains("Bytes"), "Bytes and String never share a spelling");
}

#[test]
fn shared_handles_fail_closed() {
    unsupported(SHARED, &["aliasList", "recAlias", "growCaller"]);
}

/// The list bound by the `Let` / loop state that an `Ite` / `ForRange` value defines.
fn carried_list(e: &FirExpr) -> bool {
    let list = |b: &FirBind| matches!(b.ty, FirType::List(_));
    match e {
        FirExpr::Let { binds, value, .. } if matches!(**value, FirExpr::Ite { .. }) && binds.iter().any(list) => true,
        FirExpr::ForRange { state, .. } if state.iter().any(list) => true,
        _ => {
            let mut found = false;
            e.for_each_child(&mut |c| found |= carried_list(c));
            found
        }
    }
}

/// A push inside a branch or loop body joins / carries the list like an assignment (it was
/// lost before: the code after the branch read the list from before it).
#[test]
fn in_place_updates_join_branches_and_carry_through_loops() {
    let m = fir(CARRIED);
    for name in ["growInBranch", "iota"] {
        let f = m.function(name).unwrap_or_else(|| panic!("no FIR fn `{name}`"));
        assert!(carried_list(&f.body), "{name}:\n{}", print_named(&m, name));
    }
}

#[test]
fn unmodelled_sequence_operations_fail_closed() {
    unsupported(UNSUPPORTED, &["joined", "part", "fromText", "appendAll", "nested"]);
}

/// Neon 3B-Seq P0-1: an in-place update inside a `while` condition (lowered against a copy of
/// the loop state) was dropped, so `listLength(xs) == 0` proved although the loop pushes.
const SNEAKY_WHILE: &str = r"
function sneakyWhile(n: Int) returns Int effects [alloc]
 requires n >= 0 and n <= 100
 ensures result == 0
 var xs: List<Int> = listNew()
 var k = 0
 while listPush(xs, k) <= n
   invariant k >= 0 and k <= n
   decreases n - k
   k = k + 1
 end
 return listLength(xs)
end
";

/// P0-2: a later operand updates a sequence an earlier operand already read.
const NESTED_PUSH: &str = r"
function nestedPush() returns Int effects [alloc]
 var xs: List<Int> = listNew()
 listPush(xs, listPush(xs, 42))
 return listLength(xs)
end

function nestedSet() returns Bool effects [alloc]
 var xs: List<Int> = listNew()
 return listSet(xs, listPush(xs, 1) - 1, 99)
end

function sliceAfterPush() returns Int effects [alloc]
 var b = bytesNew()
 return bytesLength(bytesSlice(b, 0, bytesPush(b, 1)))
end

function countWith(xs: List<Int>, n: Int) returns Int
 return listLength(xs) + n
end

function staleCallArg() returns Int effects [alloc]
 var xs: List<Int> = listNew()
 return countWith(xs, listPush(xs, 1))
end
";

/// P0-3: two handle parameters may alias (`mutateCheck(edit x, y)` after `let y = x`).
const MUTATE_CHECK: &str = r"
function mutateCheck(edit a: Bytes, b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures result == 0
 bytesPush(a, 7)
 return bytesLength(b)
end

function mutateCheckList(edit a: List<Int>, b: List<Int>) returns Int effects [alloc]
 requires listLength(b) == 0
 ensures result == 0
 listPush(a, 7)
 return listLength(b)
end
";

/// P0-4: a callee with two handle arguments may copy one into its `edit` parameter.
const UNSOUND_ALIAS: &str = r"
function aliasEdit(edit dst: Bytes, edit src: Bytes) returns Int effects [alloc]
 dst = src
 return 0
end

function unsoundAlias() returns Int effects [alloc]
 ensures result == 0
 var a = bytesNew()
 var b = bytesNew()
 aliasEdit(edit a, edit b)
 bytesPush(a, 1)
 return bytesLength(b)
end
";

/// P0-5: the runtime snapshots `old(b)` as its handle, which the in-place push still changes.
const OLD_HANDLE: &str = r"
function oldHandle(edit b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures bytesLength(old(b)) == 0
 return bytesPush(b, 7)
end
";

/// What the P0 fixes must keep: one `edit` handle with scalar parameters, and scalar snapshots.
const STILL_PROVABLE: &str = r"
function pushOne(edit b: Bytes, v: UInt8) returns Int effects [alloc]
 requires bytesLength(b) < 1000
 ensures bytesLength(b) == old(bytesLength(b)) + 1
 return bytesPush(b, v)
end

function setFirst(edit xs: List<Int>, v: Int) returns Bool effects [alloc]
 requires listLength(xs) > 0
 ensures listLength(xs) == old(listLength(xs))
 return listSet(xs, 0, v)
end
";

#[test]
fn neon_3b_seq_p0_repros_fail_closed() {
    unsupported(SNEAKY_WHILE, &["sneakyWhile"]);
    unsupported(NESTED_PUSH, &["nestedPush", "nestedSet", "sliceAfterPush", "staleCallArg"]);
    unsupported(MUTATE_CHECK, &["mutateCheck", "mutateCheckList"]);
    unsupported(UNSOUND_ALIAS, &["unsoundAlias"]);
    unsupported(OLD_HANDLE, &["oldHandle"]);
}

#[test]
fn single_edit_handles_and_scalar_snapshots_still_lower() {
    let m = fir(STILL_PROVABLE);
    assert!(print_named(&m, "pushOne").contains("seqpush"), "{}", print_named(&m, "pushOne"));
    assert!(print_named(&m, "setFirst").contains("seqset"), "{}", print_named(&m, "setFirst"));
}
