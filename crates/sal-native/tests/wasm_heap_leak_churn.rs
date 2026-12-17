//! WASM heap churn: repeated `List` / record-list build + drop cycles must keep linear memory flat
//! and every live counter at zero, and `sal_rt_live_allocations` must see the heap through a
//! namespaced extern too (pinned against the Cranelift JIT).
//!
//! The allocator once reused freed blocks first-fit and split them without coalescing, so a
//! `List<Int>` growing 32 -> 64 -> 128 bytes split the previous round's 128-byte block for its
//! 32-byte request and bumped fresh memory for the 128-byte one: linear memory grew on every
//! iteration although nothing leaked. A `String` stored in a container is never released on any
//! backend (`ChildKind::Plain`), so the record fixtures hold interned literals and build their
//! JSON text from them; every dynamic `String` is dropped by its scope.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, encode_hex, node_available, run_node_stdin};
use sal_native::compile_module_wasm;

/// `List<Int>` churn (explicit drop and scope release) and the live-while-alive probes.
const LIST_SAL: &str = r"
extern function sal_rt_live_allocations() returns Int

record Holder
  xs: List<Int>
  n: Int
end

function liveNow(n: Int) returns Int effects [alloc]
  return sal_rt_live_allocations()
end

function intDrop(n: Int) returns Int effects [alloc]
  var l: List<Int> = listNew()
  for i in 0..n
    listPush(l, i * 3)
  end
  let len = listLength(l)
  let _ = listDrop(l)
  return len
end

function intScope(n: Int) returns Int effects [alloc]
  let l: List<Int> = listNew()
  for i in 0..n
    listPush(l, i)
  end
  return listLength(l)
end

function intLive(n: Int) returns Int effects [alloc]
  let l: List<Int> = listNew()
  for i in 0..n
    listPush(l, i)
  end
  return sal_rt_live_allocations()
end

function wordsLive(n: Int) returns Int effects [alloc]
  let hs: List<Holder> = listNew()
  for i in 0..n
    let xs: List<Int> = listNew()
    listPush(xs, i)
    listPush(hs, Holder(xs: xs, n: i))
  end
  return sal_rt_live_allocations()
end

function liveAfter(n: Int) returns Int effects [alloc]
  let a = intDrop(n) + intScope(n) + intLive(n) + wordsLive(n)
  return sal_rt_live_allocations()
end
";

/// A `UiTree`-like record holding a `List` of multi-word records with `String` fields, filled,
/// encoded to JSON-style text, and dropped (explicitly and through a `take` parameter).
const TREE_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int

record Node
  kind: Int
  label: String
  key: String
  parent: Int
end

record Tree
  nodes: List<Node>
  root: Int
end

function liveNow(n: Int) returns Int effects [alloc]
  return sal_rt_live_allocations()
end

function labelOf(i: Int) returns String effects none
  if i % 3 == 0
    return "row"
  end
  if i % 3 == 1
    return "cell"
  end
  return "item"
end

function encode(nodes: List<Node>) returns Int effects [alloc]
  var out = "["
  for i in 0..listLength(nodes)
    let nd = listGet(nodes, i)
    let field = stringConcat(stringConcat("{\"label\":\"", nd.label), stringConcat("\",\"key\":\"", nd.key))
    out = stringConcat(stringConcat(out, field), "\"},")
  end
  out = stringConcat(out, "]")
  return stringLength(out)
end

function recJson(n: Int) returns Int effects [alloc]
  let xs: List<Node> = listNew()
  for i in 0..n
    listPush(xs, Node(kind: i, label: labelOf(i), key: labelOf(i + 1), parent: i - 1))
  end
  let len = encode(xs)
  listDrop(xs)
  return len
end

function treeNew() returns Tree effects [alloc]
  return Tree(nodes: listNew(), root: 0)
end

function treeDrop(take t: Tree) returns Unit effects [alloc]
  return
end

function treeJson(n: Int) returns Int effects [alloc]
  var t = treeNew()
  for i in 0..n
    listPush(t.nodes, Node(kind: i, label: labelOf(i), key: "k", parent: 0))
  end
  let len = encode(t.nodes)
  treeDrop(take t)
  return len
end

function liveAfter(n: Int) returns Int effects [alloc]
  let a = recJson(n) + treeJson(n)
  return sal_rt_live_allocations()
end
"#;

/// Runs `script` against a fresh instance of `src` (the host import reports no `Decimal`s) and
/// returns its `RESULT` line, or `None` without Node.js.
fn churn(src: &str, script: &str) -> Option<String> {
    if !node_available() {
        return None;
    }
    let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("WASM: {e}"));
    let js = format!(
        "const fs = require('fs');\n\
         const bytes = Uint8Array.from(Buffer.from(fs.readFileSync(0, 'utf8').trim(), 'hex'));\n\
         WebAssembly.instantiate(bytes, {{ env: {{ sal_rt_live_allocations: () => 0n }} }}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           const mem = () => e.memory.buffer.byteLength;\n\
           const strs = () => (e.__sal_rt_live_strings ? e.__sal_rt_live_strings() : 0n);\n\
           {script}\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM heap churn");
    Some(out.lines().find_map(|l| l.strip_prefix("RESULT ")).unwrap_or_else(|| panic!("no RESULT line: {out}")).to_string())
}

/// JS: calls `name(n)` `iters` times; prints memory after the warm-up call and at the end, plus
/// the live allocation / `String` counts after the first and the last call.
fn churn_script(name: &str, n: i64, iters: u32) -> String {
    format!(
        "e.{name}({n}n);\n\
         const warm = mem(), s0 = strs();\n\
         for (let k = 1; k < {iters}; k++) e.{name}({n}n);\n\
         console.log('RESULT ' + [warm, mem(), e.liveNow(0n), s0, strs()].join(' '));"
    )
}

/// `[warm_bytes, final_bytes, live_allocs, live_strings_first, live_strings_last]`.
fn churn_numbers(src: &str, name: &str, n: i64, iters: u32) -> Option<[i64; 5]> {
    let line = churn(src, &churn_script(name, n, iters))?;
    let nums: Vec<i64> = line.split(' ').map(|t| t.parse().unwrap_or_else(|e| panic!("bad RESULT `{line}`: {e}"))).collect();
    Some(nums.try_into().unwrap_or_else(|v| panic!("RESULT arity: {v:?}")))
}

fn assert_flat(label: &str, nums: [i64; 5]) {
    let [warm, last, live, s0, s1] = nums;
    eprintln!("{label}: memory {warm} -> {last} bytes, liveAllocations {live}, liveStrings {s0} -> {s1}");
    assert_eq!(last, warm, "{label}: linear memory grew from {warm} to {last} bytes");
    assert_eq!(live, 0, "{label}: leaked heap allocations");
    assert_eq!(s1, s0, "{label}: leaked Strings ({s0} interned after the first call)");
}

#[test]
fn list_int_churn_keeps_linear_memory_flat() {
    let pair = JitWasmPair::new(LIST_SAL);
    assert_eq!(pair.assert_i64_eq("intDrop", &[11]), 11);
    assert_eq!(pair.assert_i64_eq("intScope", &[11]), 11);
    for name in ["intDrop", "intScope"] {
        if let Some(nums) = churn_numbers(LIST_SAL, name, 11, 5_000) {
            assert_flat(&format!("{name}(11) x 5000"), nums);
        }
    }
    if let Some(nums) = churn_numbers(LIST_SAL, "intDrop", 300, 1_000) {
        assert_flat("intDrop(300) x 1000", nums);
    }
}

#[test]
fn record_list_json_churn_keeps_linear_memory_flat() {
    let pair = JitWasmPair::new(TREE_SAL);
    let len = pair.assert_i64_eq("recJson", &[50]);
    assert!(len > 50 * 20, "recJson(50) encodes every node: {len}");
    pair.assert_i64_eq("treeJson", &[50]);
    for n in [0, 1, 50] {
        assert_eq!(pair.assert_i64_eq("liveAfter", &[n]), 0, "leaks after liveAfter({n})");
    }
    for name in ["recJson", "treeJson"] {
        if let Some(nums) = churn_numbers(TREE_SAL, name, 50, 2_000) {
            assert_flat(&format!("{name}(50) x 2000"), nums);
        }
    }
}

#[test]
fn live_allocations_count_lists_while_alive() {
    let pair = JitWasmPair::new(LIST_SAL);
    assert_eq!(pair.assert_i64_eq("intLive", &[11]), 1, "one live List<Int> buffer");
    assert_eq!(pair.assert_i64_eq("intLive", &[0]), 1, "an empty List<Int> is live");
    assert_eq!(pair.assert_i64_eq("wordsLive", &[3]), 4, "a handle-owning list plus its 3 children");
    for n in [0, 1, 11] {
        assert_eq!(pair.assert_i64_eq("liveAfter", &[n]), 0, "leaks after liveAfter({n})");
    }
}

/// A namespaced extern imports the bare `sal_rt_live_allocations` symbol, so it must add the
/// heap's live buffers exactly like a top-level declaration (it used to read the host's `0`).
const NS_SAL: &str = r"
namespace probe
  extern function sal_rt_live_allocations() returns Int effects [ffi]

  function held(n: Int) returns Int effects [alloc, ffi]
    let before = sal_rt_live_allocations()
    let l: List<Int> = listNew()
    for i in 0..n
      listPush(l, i)
    end
    return sal_rt_live_allocations() - before
  end

  function after(n: Int) returns Int effects [alloc, ffi]
    let before = sal_rt_live_allocations()
    let r = held(n)
    return sal_rt_live_allocations() - before
  end
end
";

#[test]
fn namespaced_live_allocations_extern_sees_the_heap() {
    let pair = JitWasmPair::new(NS_SAL);
    for n in [0, 4] {
        assert_eq!(pair.assert_i64_eq("probe::held", &[n]), 1, "held({n})");
        assert_eq!(pair.assert_i64_eq("probe::after", &[n]), 0, "after({n})");
    }
}
