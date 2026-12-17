//! Wave 3A copy-on-write `Own<T>` at the SAL level, differentially on the Cranelift JIT, the
//! Cranelift AOT object, LLVM `-O3` / `-Oz` and WebAssembly 1.0: a 50,000-node tree cloned
//! 1,000 times without one extra live box, a shared fork whose left-spine edit path-copies only
//! that path while the snapshot stays intact, reflexive `==` taking the same-box fast path while
//! `NaN` payloads keep the full walk, and every scenario releasing every box.

mod common;

use common::native::{ParityCase, ParityExp, assert_all_backends_parity, fn_ir_exact};
use common::wasm_parity::{JitWasmPair, Outcome};
use common::{check_sal, node_available, run_node_wasm};
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::{LlvmBuildOptions, compile_module_wasm};

const COW_SAL: &str = r"choice Tree
  Tip
  Node(l: Own<Tree>, v: Int, r: Own<Tree>)
end
record P
  x: Int
  f: Float64
end
extern function sal_rt_live_allocations() returns Int
function grow(lo: Int, hi: Int) returns Tree effects [alloc]
  if lo > hi
    return Tip
  end
  let mid = (lo + hi) / 2
  return Node(l: own(grow(lo, mid - 1)), v: mid, r: own(grow(mid + 1, hi)))
end
function total(t: Tree) returns Int
  return match t
    case Tip
      0
    case Node(l, v, r)
      total(unbox(l)) + v + total(unbox(r))
  end
end
function rootOf(t: Tree) returns Int
  return match t
    case Tip
      0
    case Node(l, v, r)
      v
  end
end
function bumpLeft(take t: Tree) returns Tree effects [alloc]
  return match t
    case Tip
      Tip
    case Node(l, v, r)
      Node(l: own(bumpLeft(take unbox(take l))), v: v + 1000, r: r)
  end
end
function cloneMany(n: Int, k: Int) returns Int effects [alloc]
  let t = grow(1, n)
  let base = sal_rt_live_allocations()
  var grew = 0
  var roots = 0
  for i in 0..k
    let c = t
    grew = grew + sal_rt_live_allocations() - base
    roots = roots + rootOf(c)
  end
  return grew * 1000000000 + roots
end
function forkEdit(n: Int) returns Int effects [alloc]
  let t = grow(1, n)
  let before = sal_rt_live_allocations()
  let snap = t
  let edited = bumpLeft(take t)
  let added = sal_rt_live_allocations() - before
  if total(snap) != n * (n + 1) / 2
    return -1
  end
  return added * 1000000 + (total(edited) - total(snap)) / 1000
end
function eqOwn(n: Int) returns Int effects [alloc]
  let t = own(grow(1, n))
  let u = t
  let w = own(grow(1, n))
  let a = own(n)
  let b = a
  var r = 0
  if t == u
    r = r + 1
  end
  if t == w
    r = r + 10
  end
  if a == b
    r = r + 100
  end
  return r
end
function eqNaN(n: Int) returns Int effects [alloc]
  let z = 0.0
  let a = own(P(x: n, f: z / z))
  let b = a
  let c = own(P(x: n, f: 1.5))
  let d = c
  var r = 0
  if a == b
    r = r + 1
  end
  if c == d
    r = r + 10
  end
  return r
end
function leaks(n: Int) returns Int effects [alloc]
  let r = cloneMany(n, 20) + forkEdit(n) + eqOwn(n) + eqNaN(n)
  if r < 0
    return -1
  end
  return sal_rt_live_allocations()
end
";

/// The pinned outcome of every scenario: a fork edit adds exactly one box per left-spine level
/// (15 for a 50,000-node balanced tree, 3 for 7 nodes) and bumps exactly those nodes.
const CASES: &[ParityCase] = &[
    ("cloneMany", &[50_000, 1_000], ParityExp::V(25_000_000)),
    ("cloneMany", &[0, 5], ParityExp::V(0)),
    ("forkEdit", &[50_000], ParityExp::V(15_000_015)),
    ("forkEdit", &[7], ParityExp::V(3_000_003)),
    ("forkEdit", &[0], ParityExp::V(0)),
    ("eqOwn", &[64], ParityExp::V(111)),
    ("eqNaN", &[3], ParityExp::V(10)),
    ("leaks", &[300], ParityExp::V(0)),
    ("leaks", &[0], ParityExp::V(0)),
];

#[test]
fn cow_trees_forks_edits_and_eq_agree_on_jit_aot_and_llvm() {
    assert_all_backends_parity("own_cow", &check_sal(COW_SAL), CASES, true);
}

#[test]
fn cow_trees_forks_edits_and_eq_agree_on_wasm() {
    let pair = JitWasmPair::new(COW_SAL);
    for (name, args, want) in CASES {
        let ParityExp::V(v) = want else { continue };
        assert_eq!(pair.assert_same(name, args), Outcome::Value(*v), "{name}{args:?}");
    }
}

/// The reflexive `Own<Int>` / `Own<Tree>` helpers ask `sal_rt_own_same` first; the `Own<P>`
/// helper (a `Float64` field, `NaN != NaN`) never does.
#[test]
fn eq_fast_path_only_for_reflexive_payloads_in_llvm_ir() {
    if find_clang().is_none() {
        return;
    }
    let (ir, _) = emit_module_llvm_ir_with(&check_sal(COW_SAL), &LlvmBuildOptions::default()).expect("LLVM IR");
    for (helper, fast) in [("__sal_eq_Own_LInt_R", true), ("__sal_eq_Own_LTree_R", true), ("__sal_eq_Own_LP_R", false)] {
        let body = fn_ir_exact(&ir, helper);
        assert_eq!(body.contains("@\"sal_rt_own_same\"("), fast, "{helper}:\n{body}");
    }
}

/// `Secret<Own<T>>` on WebAssembly: a secret box shared by an `O(1)` clone is zeroed in linear
/// memory at its last release; the plain twin (the scanner's control) leaves its word behind.
const SECRET_FORK_SAL: &str = "function secretFork(x: UInt64) returns Int effects [alloc]
  let o = own(secret<UInt64>(x))
  let p = o
  let _ = p
  let _ = o
  return 9
end
function plainFork(x: UInt64) returns Int effects [alloc]
  let o = own(x)
  let p = o
  let _ = p
  let _ = o
  return 8
end
";

#[test]
fn secret_own_fork_is_zeroed_in_wasm_linear_memory_at_its_last_release() {
    if !node_available() {
        return;
    }
    let wasm = compile_module_wasm(&check_sal(SECRET_FORK_SAL)).expect("WASM");
    let script = "const magic = 0x5ec2e7c0ffee1234n;
const scan = () => { const dv = new DataView(e.memory.buffer);
  for (let a = 0; a + 8 <= e.memory.buffer.byteLength; a += 8) if (dv.getBigInt64(a, true) === magic) return true;
  return false; };
if (e.secretFork(magic) !== 9n) throw new Error('secretFork result');
if (scan()) throw new Error('secret survived its last release');
if (e.plainFork(magic) !== 8n) throw new Error('plainFork result');
if (!scan()) throw new Error('scanner control: a plain box keeps its word');
";
    run_node_wasm(&wasm.bytes, script);
}

/// Neon P0: `let b = a` of an `Own<Own<..>>` whose inner box holds a secret is an `O(1)` alias
/// of the outer box only, so the inner box has `rc == 1`. The scope-exit scrub of `a` must not
/// zero that inner box while `b` still reads it: `sal_rt_own_scrub` only marks, and the final
/// `rc == 0` release zeroes. `repro` is the exact reproducer (`99`, not `0`); `reproRec` reads a
/// plain field of a secret-marked inner box; `reproPlain` is the scanner's control twin.
const NESTED_SECRET_SAL: &str = "record K
  k: Secret<Int>
  v: Int
end
record Q
  k: Int
  v: Int
end
function repro(x: Int) returns Secret<Int> effects [alloc]
  var b = own(own(secret<Int>(1)))
  if x != 0
    let a = own(own(secret<Int>(x)))
    b = a
  end
  return unbox(unbox(b))
end
function reproRec(x: Int) returns Int effects [alloc]
  var b = own(own(K(k: secret<Int>(1), v: 1)))
  if x != 0
    let a = own(own(K(k: secret<Int>(x), v: 99)))
    b = a
  end
  return unbox(unbox(b)).v
end
function reproPlain(x: Int) returns Int effects [alloc]
  var b = own(own(Q(k: 1, v: 1)))
  if x != 0
    let a = own(own(Q(k: x, v: 98)))
    b = a
  end
  return unbox(unbox(b)).v
end
";

/// `reproLeaks`: every box released (needs the host `sal_rt_live_allocations` import, so it is
/// kept out of the bare linear-memory scan below).
const NESTED_LEAKS_SAL: &str = "extern function sal_rt_live_allocations() returns Int
function reproLeaks(x: Int) returns Int effects [alloc]
  if reproRec(x) != 99
    return -1
  end
  return sal_rt_live_allocations()
end
";

const NESTED_CASES: &[ParityCase] = &[
    ("repro", &[99], ParityExp::V(99)),
    ("reproRec", &[0x5EC7], ParityExp::V(99)),
    ("reproPlain", &[0x5EC7], ParityExp::V(98)),
    ("reproLeaks", &[0x5EC7], ParityExp::V(0)),
];

#[test]
fn nested_secret_alias_survives_the_scrub_of_its_twin_on_jit_aot_and_llvm() {
    let src = format!("{NESTED_SECRET_SAL}{NESTED_LEAKS_SAL}");
    assert_all_backends_parity("own_nested_secret", &check_sal(&src), NESTED_CASES, true);
}

/// The same reproducer on WebAssembly (against the JIT), then the inner box zeroed in linear
/// memory once `b` drops: no copy of the secret word survives, while the plain twin's does.
#[test]
fn nested_secret_alias_survives_on_wasm_and_is_zeroed_once_it_drops() {
    let pair = JitWasmPair::new(&format!("{NESTED_SECRET_SAL}{NESTED_LEAKS_SAL}"));
    for (name, args, want) in NESTED_CASES {
        let ParityExp::V(v) = want else { continue };
        assert_eq!(pair.assert_same(name, args), Outcome::Value(*v), "{name}{args:?}");
    }
    if !node_available() {
        return;
    }
    let wasm = compile_module_wasm(&check_sal(NESTED_SECRET_SAL)).expect("WASM");
    let script = "const magic = 0x5ec2e7c0ffee4321n;
const scan = () => { const dv = new DataView(e.memory.buffer);
  for (let a = 0; a + 8 <= e.memory.buffer.byteLength; a += 8) if (dv.getBigInt64(a, true) === magic) return true;
  return false; };
if (e.repro(99n) !== 99n) throw new Error('repro: the live alias was zeroed');
if (e.reproRec(magic) !== 99n) throw new Error('reproRec: the live alias was zeroed');
if (scan()) throw new Error('the inner secret box survived its last release');
if (e.reproPlain(magic) !== 98n) throw new Error('reproPlain result');
if (!scan()) throw new Error('scanner control: a plain box keeps its word');
";
    run_node_wasm(&wasm.bytes, script);
}
