//! `ChildKind::Str`: a `String` stored in a container slot or a record field of one is owned by
//! the container (pinned against the Cranelift JIT, which links `runtime/words.rs`).
//!
//! Every write stores the slot's own copy (an interned literal is shared: it is immortal), an
//! overwrite / removal / final drop releases it, a `CoW` split copies it, `queuePop` moves it out,
//! and a read that outlives its statement gets its own `sal_rt_str_clone` copy (`R5`), so the
//! scope-exit release of a local can never free a string a container still holds. Before, every
//! such `String` was a plain word: dropping the container leaked it on both backends (a 50-node
//! record list of dynamic strings grew WASM linear memory on every call until it ran out).

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin, run_node_wasm};
use sal_native::compile_module_wasm;
use sal_native::runtime::{sal_rt_live_allocations, sal_rt_live_strings};
use sal_native::wasm::compile_heap_probe_module;

/// Shared helpers: integer formatting built from fresh `stringSlice` / `stringConcat` values.
const FMT_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int

record NodeRec
  kind: Int
  label: String
  key: String
  parent: Int
end

record Item
  id: Int
  name: String
end

function liveNow(n: Int) returns Int effects [alloc]
  return sal_rt_live_allocations()
end

function digit(d: Int) returns String effects [alloc]
  return stringSlice("0123456789", d, d + 1)
end

function formatInt64(n: Int) returns String effects [alloc]
  if n < 0
    return stringConcat("-", formatInt64(0 - n))
  end
  if n < 10
    return digit(n)
  end
  return stringConcat(formatInt64(n / 10), digit(n % 10))
end
"#;

/// A `UiTree`-like `List<NodeRec>` whose nodes all hold dynamically built `String`s, encoded to
/// JSON-style text through field reads, then dropped explicitly or by the scope exit.
const TREE_SAL: &str = r#"
function encode(nodes: List<NodeRec>) returns Int effects [alloc]
  var out = "["
  for i in 0..listLength(nodes)
    let nd = listGet(nodes, i)
    let field = stringConcat(stringConcat("{\"label\":\"", nd.label), stringConcat("\",\"key\":\"", nd.key))
    out = stringConcat(stringConcat(out, field), "\"},")
  end
  out = stringConcat(out, "]")
  return stringLength(out)
end

function dynTree(n: Int) returns Int effects [alloc]
  let xs: List<NodeRec> = listNew()
  for i in 0..n
    let label = stringConcat("node-", formatInt64(i))
    listPush(xs, NodeRec(kind: i, label: label, key: stringConcat(formatInt64(i * 7), "-k"), parent: i - 1))
  end
  let len = encode(xs)
  listDrop(xs)
  return len
end

function dynTreeScope(n: Int) returns Int effects [alloc]
  let xs: List<NodeRec> = listNew()
  for i in 0..n
    listPush(xs, NodeRec(kind: i, label: stringConcat("n", formatInt64(i)), key: "k", parent: 0))
  end
  return encode(xs)
end
"#;

/// `List<String>`, `Map<Int, String>`, `Queue<String>` and `Pool<Item>`: writes, overwrites,
/// removals, `CoW` clones, pops and reads of dynamically built strings. Accumulators end with
/// `return stringConcat(out, "")`: a returned local's alias group is pinned, so the values a
/// `return out` accumulator overwrote are never released (a scope-release limit that has nothing
/// to do with containers; `out = stringConcat(out, listGet(xs, i))` itself releases them).
const OPS_SAL: &str = r#"
function listStr(n: Int) returns String effects [alloc]
  let xs: List<String> = listNew()
  for i in 0..n
    listPush(xs, stringConcat("v", formatInt64(i)))
  end
  listSet(xs, 0, stringConcat("first-", formatInt64(n)))
  listSet(xs, 1, "lit")
  let c = listClone(xs)
  listSet(c, 2, "cow")
  listPush(c, stringConcat("tail", formatInt64(n)))
  var out = ""
  for i in 0..listLength(xs)
    out = stringConcat(out, listGet(xs, i))
  end
  out = stringConcat(out, "|")
  for i in 0..listLength(c)
    out = stringConcat(out, listGet(c, i))
  end
  listDrop(c)
  return stringConcat(out, "")
end

function readSurvives(n: Int) returns String effects [alloc]
  let xs: List<String> = listNew()
  listPush(xs, stringConcat("a-", formatInt64(n)))
  let s = listGet(xs, 0)
  listSet(xs, 0, stringConcat("b-", formatInt64(n + 1)))
  listDrop(xs)
  return stringConcat(s, "!")
end

function mapStr(n: Int) returns String effects [alloc]
  let m: Map<Int, String> = mapNew()
  for i in 0..n
    mapSet(m, i, stringConcat("m", formatInt64(i * i)))
  end
  mapSet(m, 1, stringConcat("over", formatInt64(n)))
  mapRemove(m, 2)
  let c = mapClone(m)
  mapSet(c, 0, "lit")
  var out = mapGet(m, 0)
  for i in 0..n
    if mapHas(c, i)
      out = stringConcat(stringConcat(out, ","), mapGet(c, i))
    end
  end
  return stringConcat(out, "")
end

function mapRec(n: Int) returns String effects [alloc]
  let m: Map<Int, Item> = mapNew()
  for i in 0..n
    mapSet(m, i, Item(id: i, name: stringConcat("r", formatInt64(i))))
  end
  mapSet(m, 0, Item(id: 9, name: stringConcat("z", formatInt64(n))))
  mapRemove(m, 1)
  let got = mapGet(m, 0)
  mapDrop(m)
  return stringConcat(got.name, formatInt64(got.id))
end

function queueStr(n: Int) returns String effects [alloc]
  let q: Queue<String> = queueNew()
  for i in 0..n
    queuePush(q, stringConcat("q", formatInt64(i)))
  end
  let c = queueClone(q)
  var out = queuePeek(q)
  let first = queuePop(q)
  out = stringConcat(out, first)
  queuePush(c, "lit")
  while queueLength(c) > 0
    out = stringConcat(out, queuePop(c))
  end
  return stringConcat(out, "")
end

function queueRec(n: Int) returns String effects [alloc]
  let q: Queue<Item> = queueNew()
  for i in 0..n
    queuePush(q, Item(id: i, name: stringConcat("i", formatInt64(i))))
  end
  let head = queuePop(q)
  let next = queuePeek(q)
  return stringConcat(head.name, next.name)
end

function poolRec(n: Int) returns String effects [alloc]
  let p: Pool<Item> = poolNew()
  let a = poolAlloc(p, Item(id: 1, name: stringConcat("a", formatInt64(n))))
  let b = poolAlloc(p, Item(id: 2, name: stringConcat("b", formatInt64(n))))
  poolSet(p, a, Item(id: 3, name: stringConcat("c", formatInt64(n))))
  let got = poolGet(p, a)
  poolFree(p, b)
  let d = poolAlloc(p, Item(id: 4, name: "lit"))
  let out = stringConcat(stringConcat(got.name, poolGet(p, d).name), formatInt64(got.id))
  poolDrop(p)
  return out
end

function allOps(n: Int) returns Int effects [alloc]
  let a = stringLength(listStr(n)) + stringLength(readSurvives(n)) + stringLength(mapStr(n))
  let b = stringLength(mapRec(n)) + stringLength(queueStr(n)) + stringLength(queueRec(n))
  return a + b + stringLength(poolRec(n))
end

function liveAfter(n: Int) returns Int effects [alloc]
  let total = allOps(n)
  return sal_rt_live_allocations()
end
"#;

/// Audit 2/2 M1: an `R5` read handed to a user call that overwrites a loop accumulator. Its
/// `$al` copy is declared in the loop body, so only the overwrite can release it (it leaked one
/// `String` per iteration); `longer` sometimes hands the copy back as the new value (`keep`).
const USER_SAL: &str = r#"
function keepFirst(a: String, b: String) returns String effects none
  return a
end

function longer(a: String, b: String) returns String effects none
  if stringLength(b) > stringLength(a)
    return b
  end
  return a
end

function viaUser(n: Int) returns String effects [alloc]
  let xs: List<String> = listNew()
  listPush(xs, stringConcat("x", formatInt64(n)))
  listPush(xs, stringConcat("y", formatInt64(n)))
  var out = stringConcat("o", formatInt64(n))
  for i in 0..n
    out = keepFirst(out, listGet(xs, 1))
  end
  return stringConcat(out, "")
end

function best(n: Int) returns String effects [alloc]
  let xs: List<String> = listNew()
  for i in 0..n
    listPush(xs, stringConcat(digit(i % 10), formatInt64(i * i)))
  end
  var b = ""
  for i in 0..n
    b = longer(b, listGet(xs, i))
  end
  return stringConcat(b, "")
end
"#;

/// Audit 2/2 M2: read-only `String` queries of a container read need no `sal_rt_str_clone`
/// copy (`firstCopy` binds the read, so it keeps one: the check is not vacuous).
const QUERY_SAL: &str = r#"
function lenFirst(xs: List<String>) returns Int effects none
  return stringLength(listGet(xs, 0))
end

function countKey(xs: List<String>, key: String) returns Int effects none
  var hits = 0
  for i in 0..listLength(xs)
    if stringEquals(listGet(xs, i), key)
      hits = hits + 1
    end
  end
  return hits
end

function firstCopy(xs: List<String>) returns Int effects none
  let s = listGet(xs, 0)
  return stringLength(s)
end

function queries(n: Int) returns Int effects [alloc]
  let xs: List<String> = listNew()
  for i in 0..n
    listPush(xs, stringConcat("k", formatInt64(i % 3)))
  end
  return lenFirst(xs) * 1000 + countKey(xs, "k1") + firstCopy(xs) * 0
end
"#;

fn module(parts: &[&str]) -> String {
    parts.concat()
}

/// JIT: `[live_allocations, live_strings after the first call, after the last]` over `iters`
/// calls of `name(n)` on one runtime (the first call interns the literals).
fn jit_str_churn(pair: &JitWasmPair, name: &str, n: i64, iters: u32) -> [i64; 3] {
    let _guard = lock_and_reset();
    let call = || pair.jit.call_i64(name, &[n]).unwrap_or_else(|e| panic!("JIT {name}({n}): {e}"));
    call();
    let s0 = sal_rt_live_strings();
    for _ in 1..iters {
        call();
    }
    [sal_rt_live_allocations(), s0, sal_rt_live_strings()]
}

/// WASM in Node: `[warm_bytes, final_bytes, live_allocs, live_strings_first, live_strings_last]`
/// over `iters` calls of `name(n)` on one instance, or `None` without Node.js.
fn wasm_str_churn(src: &str, name: &str, n: i64, iters: u32) -> Option<[i64; 5]> {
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
           const strs = () => e.__sal_rt_live_strings();\n\
           e.{name}({n}n);\n\
           const warm = mem(), s0 = strs();\n\
           for (let k = 1; k < {iters}; k++) e.{name}({n}n);\n\
           console.log('RESULT ' + [warm, mem(), e.liveNow(0n), s0, strs()].join(' '));\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM String container churn");
    let line = out.lines().find_map(|l| l.strip_prefix("RESULT ")).unwrap_or_else(|| panic!("no RESULT line: {out}"));
    let nums: Vec<i64> = line.split(' ').map(|t| t.parse().unwrap_or_else(|e| panic!("bad RESULT `{line}`: {e}"))).collect();
    Some(nums.try_into().unwrap_or_else(|v| panic!("RESULT arity: {v:?}")))
}

/// Both backends: no leaked allocation and no leaked dynamic `String` over `iters` calls, and
/// (WASM) linear memory flat after the warm-up call. Returns the WASM numbers.
fn assert_no_string_leak(src: &str, pair: &JitWasmPair, name: &str, n: i64, iters: u32) -> Option<[i64; 5]> {
    let [live, s0, s1] = jit_str_churn(pair, name, n, iters);
    eprintln!("JIT {name}({n}) x {iters}: liveAllocations {live}, liveStrings {s0} -> {s1}");
    assert_eq!((live, s1), (0, s0), "JIT {name}({n}) x {iters}: leaked allocations or Strings");
    let nums = wasm_str_churn(src, name, n, iters)?;
    let [warm, last, wlive, w0, w1] = nums;
    eprintln!("WASM {name}({n}) x {iters}: memory {warm} -> {last} bytes, liveAllocations {wlive}, liveStrings {w0} -> {w1}");
    assert_eq!((last, wlive, w1), (warm, 0, w0), "WASM {name}({n}) x {iters}: memory grew or leaked");
    Some(nums)
}

#[test]
fn dynamic_string_record_list_churn_keeps_memory_flat() {
    let src = module(&[FMT_SAL, TREE_SAL]);
    let pair = JitWasmPair::new(&src);
    let len = pair.assert_i64_eq("dynTree", &[50]);
    assert!(len > 50 * 25, "dynTree(50) encodes every node: {len}");
    assert_eq!(pair.assert_i64_eq("dynTreeScope", &[50]), pair.assert_i64_eq("dynTreeScope", &[50]));
    for name in ["dynTree", "dynTreeScope"] {
        if let Some([_, last, ..]) = assert_no_string_leak(&src, &pair, name, 50, 2_000) {
            assert_eq!(last, 131_072, "{name}(50) x 2000 stays within the initial 2 pages");
        }
    }
}

#[test]
fn string_container_ops_match_jit_exactly() {
    let pair = JitWasmPair::new(&module(&[FMT_SAL, OPS_SAL]));
    assert_eq!(pair.assert_str_eq("listStr", &[5]), "first-5litv2v3v4|first-5litcowv3v4tail5");
    assert_eq!(pair.assert_str_eq("readSurvives", &[5]), "a-5!");
    assert_eq!(pair.assert_str_eq("mapStr", &[4]), "m0,lit,over4,m9");
    assert_eq!(pair.assert_str_eq("mapRec", &[3]), "z39");
    assert_eq!(pair.assert_str_eq("queueStr", &[3]), "q0q0q0q1q2lit");
    assert_eq!(pair.assert_str_eq("queueRec", &[3]), "i0i1");
    assert_eq!(pair.assert_str_eq("poolRec", &[7]), "c7lit3");
    for n in [3, 4, 12] {
        assert_eq!(pair.assert_i64_eq("liveAfter", &[n]), 0, "leaks after liveAfter({n})");
    }
}

#[test]
fn string_container_ops_release_every_string() {
    let src = module(&[FMT_SAL, OPS_SAL]);
    let pair = JitWasmPair::new(&src);
    for name in ["listStr", "readSurvives", "mapStr", "mapRec", "queueStr", "queueRec", "poolRec"] {
        let wrapper = format!("{src}\nfunction w{name}(n: Int) returns Int effects [alloc]\n  return stringLength({name}(n))\nend\n");
        let wpair = JitWasmPair::new(&wrapper);
        assert_no_string_leak(&wrapper, &wpair, &format!("w{name}"), 6, 300);
    }
    assert_no_string_leak(&src, &pair, "allOps", 6, 300);
}

/// M1: `out = keepFirst(out, listGet(xs, 1))` / `b = longer(b, listGet(xs, i))` give the exact
/// result and leak no `String` (JIT and WASM) for `n = 1, 10, 100`.
#[test]
fn user_call_read_copies_in_loops_are_released() {
    let src = module(&[FMT_SAL, USER_SAL]);
    let pair = JitWasmPair::new(&src);
    for (n, via, best) in [(1, "o1", "00"), (10, "o10", "416"), (100, "o100", "21024")] {
        assert_eq!(pair.assert_str_eq("viaUser", &[n]), via);
        assert_eq!(pair.assert_str_eq("best", &[n]), best);
    }
    for name in ["viaUser", "best"] {
        let wrapper = format!("{src}\nfunction w{name}(n: Int) returns Int effects [alloc]\n  return stringLength({name}(n))\nend\n");
        let wpair = JitWasmPair::new(&wrapper);
        for n in [1, 10, 100] {
            assert_no_string_leak(&wrapper, &wpair, &format!("w{name}"), n, 20);
        }
    }
}

/// Calls of `sal_rt_str_clone` in `MIR` text (Debug) or LLVM IR text.
fn str_clones(text: &str) -> usize {
    text.lines().filter(|l| l.contains("sal_rt_str_clone") && !l.trim_start().starts_with("declare")).count()
}

/// M2: `stringLength` / `stringEquals` of a container read copy nothing in the backend `SAL-MIR`
/// (scope releases included; WASM lowers exactly this `MIR`) nor in LLVM IR, and stay exact and
/// leak-free on JIT and WASM.
#[test]
fn string_queries_of_container_reads_do_not_copy() {
    let src = module(&[FMT_SAL, QUERY_SAL]);
    let checked = check_sal(&src);
    let mut mir = sal_mir::mir::lower_module_to_mir(&checked, None).unwrap_or_else(|e| panic!("MIR: {e:?}"));
    sal_mir::mir::own_pass::insert_scope_releases(&mut mir);
    for (name, copies) in [("lenFirst", 0), ("countKey", 0), ("firstCopy", 1)] {
        let f = mir.functions.iter().find(|f| f.name == name).unwrap_or_else(|| panic!("no MIR fn {name}"));
        assert_eq!(str_clones(&format!("{:#?}", f.body)).min(1), copies, "MIR {name}: {:#?}", f.body);
        let ir = sal_native::llvm::emit_module_llvm_ir(&checked, Some(&[name])).unwrap_or_else(|e| panic!("LLVM {name}: {e}"));
        assert_eq!(str_clones(&ir).min(1), copies, "LLVM {name}:\n{ir}");
    }
    let pair = JitWasmPair::new(&src);
    for (n, want) in [(1, 2000), (10, 2003), (100, 2033)] {
        assert_eq!(pair.assert_i64_eq("queries", &[n]), want);
        assert_no_string_leak(&src, &pair, "queries", n, 20);
    }
}

/// L1: the WASM `sal_rt_str_clone` traps on a `SECRET_AUX`-marked `String` (like the native
/// `clone_str`), so a secret never becomes an unscrubbed plain copy; a plain one still copies.
#[test]
fn wasm_str_clone_rejects_a_secret_marked_string() {
    let helpers = ["__sal_js_str_new", "__sal_js_str_drop", "sal_rt_str_clone", "sal_rt_secret_scrub_str"];
    let bytes = compile_heap_probe_module(&helpers, 4).unwrap_or_else(|e| panic!("str clone probe: {e}"));
    if node_available() {
        run_node_wasm(
            &bytes,
            "const NEW = e.__sal_js_str_new, DROP = e.__sal_js_str_drop, CL = e.sal_rt_str_clone, SC = e.sal_rt_secret_scrub_str;\n\
             const p = NEW(8);\n\
             const q = CL(p);\n\
             if (q === 0n || q === p) throw new Error('a plain string clones to a fresh copy: ' + q);\n\
             DROP(q);\n\
             if (CL(0n) !== 0n) throw new Error('null clones to null');\n\
             SC(p);\n\
             mustTrap('clone of a secret string', () => CL(p));\n",
        );
    }
}
