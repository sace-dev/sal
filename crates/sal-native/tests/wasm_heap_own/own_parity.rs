//! SAL `Own<T>` programs on the Cranelift JIT and WebAssembly 1.0: recursive lists, trees and
//! ASTs, deep-clone isolation, `take` ownership transfer, owning loops / joins / arrays, and
//! leak checks through `sal_rt_live_allocations` (which a WASM module answers from its own heap).

use super::common::wasm_parity::{JitWasmPair, Outcome};
use super::common::{check_sal, node_available, run_node_wasm};
use super::sal::{NODE_SAL, OWN_EDGE_SAL};
use sal_native::compile_module_wasm;

/// Expected outcome of one differential call.
enum Exp {
    V(i64),
    Trap,
}

fn run(src: &str, cases: &[(&str, &[i64], Exp)]) {
    let pair = JitWasmPair::new(src);
    for (name, args, want) in cases {
        let got = pair.assert_same(name, args);
        match want {
            Exp::V(v) => assert_eq!(got, Outcome::Value(*v), "{name}{args:?}"),
            Exp::Trap => assert_eq!(got, Outcome::Trap, "{name}{args:?}"),
        }
    }
}

#[test]
fn own_linked_lists_clone_sum_mutate_and_free_every_node() {
    run(NODE_SAL, &[
        ("ownLeaks", &[300], Exp::V(400)), ("ownLeaks", &[0], Exp::V(0)), ("ownLeaks", &[1], Exp::V(101)),
        ("liveDuring", &[300], Exp::V(300)), ("liveDuring", &[0], Exp::V(0)),
    ]);
}

#[test]
fn own_scalars_arrays_trees_loops_and_joins_match_the_jit() {
    run(OWN_EDGE_SAL, &[
        ("scalars", &[3], Exp::V(151_614)), ("arrays", &[1], Exp::V(143_044)), ("arrays", &[5], Exp::Trap),
        ("arrays", &[-1], Exp::Trap), ("flow", &[5], Exp::V(82_090_005)), ("flow", &[10], Exp::V(82_140_010)),
        ("flow", &[0], Exp::V(82_000_000)), ("edgeLeaks", &[5], Exp::V(0)), ("edgeLeaks", &[0], Exp::V(0)),
    ]);
}

/// An `Own<Expr>` AST and an `Own<Tree>` binary tree: evaluation, deep-clone isolation, `take`
/// of a subtree, an allocation churn loop, and the live-box count after every scenario.
const AST_SAL: &str = r#"choice Expr
  Lit(v: Int)
  Add(a: Own<Expr>, b: Own<Expr>)
  Mul(a: Own<Expr>, b: Own<Expr>)
end
choice Tree
  Tip
  Node(l: Own<Tree>, v: Int, r: Own<Tree>)
end
extern function sal_rt_live_allocations() returns Int
function eval(e: Expr) returns Int
  return match e
    case Lit(v)
      v
    case Add(a, b)
      eval(unbox(a)) + eval(unbox(b))
    case Mul(a, b)
      eval(unbox(a)) * eval(unbox(b))
  end
end
function poly(x: Int, d: Int) returns Expr effects [alloc]
  if d == 0
    return Lit(v: x)
  end
  return Add(a: own(Mul(a: own(Lit(v: x)), b: own(Lit(v: 2)))), b: own(poly(x, d - 1)))
end
function setLeft(take e: Expr, v: Int) returns Expr effects [alloc]
  return match e
    case Add(a, b)
      Add(a: own(Lit(v: v)), b: b)
    case Mul(a, b)
      Mul(a: own(Lit(v: v)), b: b)
    case Lit(w)
      Lit(v: v + w)
  end
end
function astClone(x: Int, d: Int) returns Int effects [alloc]
  let e = poly(x, d)
  let copy = e
  let changed = setLeft(take e, 1000)
  return eval(changed) * 10000 + eval(copy)
end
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
function count(t: Tree) returns Int
  return match t
    case Tip
      0
    case Node(l, v, r)
      count(unbox(l)) + 1 + count(unbox(r))
  end
end
function rightOf(take t: Tree) returns Tree effects [alloc]
  return match t
    case Tip
      Tip
    case Node(l, v, r)
      unbox(take r)
  end
end
function treeScenario(n: Int) returns Int effects [alloc]
  let t = grow(1, n)
  let copy = t
  let right = rightOf(take t)
  return total(copy) * 1000000 + total(right) * 1000 + count(right)
end
function churn(rounds: Int) returns Int effects [alloc]
  var acc = 0
  for r in 0..rounds
    let e = poly(r % 7, 20)
    let t = grow(1, 15)
    acc = acc + eval(e) + count(t)
  end
  return acc
end
function leaks(n: Int) returns Int effects [alloc]
  let r = astClone(n, 6) + treeScenario(n) + churn(n)
  if r == 0
    return -1
  end
  return sal_rt_live_allocations()
end
function holding(n: Int) returns Int effects [alloc]
  let e = poly(1, n)
  return sal_rt_live_allocations()
end
"#;

#[test]
fn own_ast_and_binary_tree_clone_take_churn_and_release_everything() {
    run(AST_SAL, &[
        ("astClone", &[3, 4], Exp::V(10_210_027)), ("astClone", &[0, 0], Exp::V(10_000_000)),
        ("treeScenario", &[15], Exp::V(120_084_007)), ("treeScenario", &[0], Exp::V(0)),
        ("churn", &[30], Exp::V(3_935)), ("leaks", &[7], Exp::V(0)), ("leaks", &[40], Exp::V(0)),
        ("holding", &[10], Exp::V(40)),
    ]);
}

/// The JIT agrees `astClone` overflows identically (checked arithmetic inside a deep tree).
#[test]
fn own_tree_arithmetic_traps_match() {
    run(AST_SAL, &[("astClone", &[i64::MAX / 4, 3], Exp::Trap)]);
}

/// A secret box and a plain box holding the same magic word: once each call returns, the freed
/// secret box (and its staging) left no copy anywhere in linear memory; the plain one did.
const SECRET_SAL: &str = "function secretBox(x: UInt64) returns Int effects [alloc]\n  let o = own(secret<UInt64>(x))\n  let _ = o\n  return 9\nend
function plainBox(x: UInt64) returns Int effects [alloc]\n  let o = own(x)\n  let _ = o\n  return 8\nend
";

const SECRET_SCRIPT: &str = r"
const magic = 0x5EC12E75EC12E7n;
const seen = () => {
  const dv = new DataView(e.memory.buffer);
  for (let a = 0; a + 8 <= e.memory.buffer.byteLength; a += 8) if (dv.getBigInt64(a, true) === magic) return true;
  return false;
};
if (e.secretBox(magic) !== 9n) throw new Error('secretBox result');
if (seen()) throw new Error('a freed secret Own box left its payload in linear memory');
if (e.plainBox(magic) !== 8n) throw new Error('plainBox result');
if (!seen()) throw new Error('control: a plain box keeps its freed payload, so the scan must find it');
";

#[test]
fn secret_own_payloads_are_zeroed_in_wasm_linear_memory() {
    run(SECRET_SAL, &[("secretBox", &[0x005E_C12E_75EC_12E7], Exp::V(9)), ("plainBox", &[7], Exp::V(8))]);
    let wasm = compile_module_wasm(&check_sal(SECRET_SAL)).unwrap_or_else(|e| panic!("WASM: {e}"));
    if node_available() {
        run_node_wasm(&wasm.bytes, SECRET_SCRIPT);
    }
}
