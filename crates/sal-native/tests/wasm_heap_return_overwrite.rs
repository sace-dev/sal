//! A returned accumulator still releases every value it overwrote (Cranelift JIT and WASM).
//!
//! `var out = ""; for .. out = stringConcat(out, ..) end; return out` used to leak one `String`
//! per overwrite: the scope-release pass pinned the whole alias group of a returned local, so it
//! skipped the overwrite releases too, not only the scope-exit release of the returned value.
//! A value an overwrite replaced is dead (released with `keep` = the new value); only the final
//! value escapes. A group that also holds a parameter stays pinned (the old value may be the
//! caller's), so `var out = p; if c .. out = stringConcat(out, ..) end; return out` never frees `p`.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin};
use sal_native::compile_module_wasm;
use sal_native::runtime::{sal_rt_live_allocations, sal_rt_live_strings};

/// Accumulators returned directly (no `return stringConcat(out, "")` workaround).
const ACC_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int

function liveNow(n: Int) returns Int effects [alloc]
  return sal_rt_live_allocations()
end

function digit(d: Int) returns String effects [alloc]
  return stringSlice("0123456789", d, d + 1)
end

function joinN(n: Int) returns String effects [alloc]
  var out = ""
  for i in 0..n
    out = stringConcat(out, "ab")
  end
  return out
end

function seqDigits(n: Int) returns String effects [alloc]
  var out = digit(n % 10)
  out = stringConcat(out, digit((n + 1) % 10))
  out = stringConcat(out, "-")
  out = stringConcat(out, digit((n + 2) % 10))
  return out
end

function maybeExtend(p: String, grow: Bool) returns String effects [alloc]
  var out = p
  if grow
    out = stringConcat(out, "x")
  end
  return out
end

function keepParam(n: Int) returns String effects [alloc]
  let p = stringConcat("p", digit(n % 10))
  let a = maybeExtend(p, n % 2 == 0)
  let b = maybeExtend(p, false)
  return stringConcat(stringConcat(a, b), p)
end

function wjoinN(n: Int) returns Int effects [alloc]
  return stringLength(joinN(n))
end

function wseqDigits(n: Int) returns Int effects [alloc]
  return stringLength(seqDigits(n))
end

function wkeepParam(n: Int) returns Int effects [alloc]
  return stringLength(keepParam(n))
end
"#;

/// A `UiTree`-like `List<NodeRec>` plus a `List<String>`, built per frame and encoded by an
/// `encodeFrame`-style accumulator that returns `out` itself (its lists die at its scope exit).
const FRAME_SAL: &str = r#"
record NodeRec
  kind: Int
  label: String
  key: String
end

function encodeFrame(n: Int) returns String effects [alloc]
  let nodes: List<NodeRec> = listNew()
  let keys: List<String> = listNew()
  for i in 0..n
    listPush(nodes, NodeRec(kind: i, label: stringConcat("n", digit(i % 10)), key: stringConcat(digit(i % 7), "k")))
    listPush(keys, stringConcat("key", digit(i % 10)))
  end
  var out = "{\"nodes\":["
  for i in 0..listLength(nodes)
    let nd = listGet(nodes, i)
    out = stringConcat(stringConcat(out, "{\"label\":\""), nd.label)
    out = stringConcat(stringConcat(out, "\",\"key\":\""), nd.key)
    out = stringConcat(out, "\"},")
  end
  out = stringConcat(out, "],\"keys\":[")
  for i in 0..listLength(keys)
    out = stringConcat(stringConcat(out, listGet(keys, i)), ",")
  end
  out = stringConcat(out, "]}")
  return out
end

function frames(n: Int) returns Int effects [alloc]
  var total = 0
  for f in 0..4
    let frame = encodeFrame(n)
    total = total + stringLength(frame)
  end
  return total
end
"#;

/// `[live_allocations, live_strings after the first call, after the last]` on the JIT, then
/// `[memory after the warm-up call, memory at the end, live_allocations, live_strings first,
/// live_strings last]` in Node (`None` without it), over `iters` calls of `name(n)`.
fn return_churn(src: &str, pair: &JitWasmPair, name: &str, n: i64, iters: u32) -> ([i64; 3], Option<[i64; 5]>) {
    let jit = {
        let _guard = lock_and_reset();
        let call = || pair.jit.call_i64(name, &[n]).unwrap_or_else(|e| panic!("JIT {name}({n}): {e}"));
        call();
        let s0 = sal_rt_live_strings();
        (1..iters).for_each(|_| {
            call();
        });
        [sal_rt_live_allocations(), s0, sal_rt_live_strings()]
    };
    if !node_available() {
        return (jit, None);
    }
    let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("WASM: {e}"));
    let js = format!(
        "const fs = require('fs');\n\
         const bytes = Uint8Array.from(Buffer.from(fs.readFileSync(0, 'utf8').trim(), 'hex'));\n\
         WebAssembly.instantiate(bytes, {{ env: {{ sal_rt_live_allocations: () => 0n }} }}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           const mem = () => e.memory.buffer.byteLength;\n\
           e.{name}({n}n);\n\
           const warm = mem(), s0 = e.__sal_rt_live_strings();\n\
           for (let k = 1; k < {iters}; k++) e.{name}({n}n);\n\
           console.log('CHURN ' + [warm, mem(), e.liveNow(0n), s0, e.__sal_rt_live_strings()].join(' '));\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM returned accumulator churn");
    let line = out.lines().find_map(|l| l.strip_prefix("CHURN ")).unwrap_or_else(|| panic!("no CHURN line: {out}"));
    let nums: Vec<i64> = line.split(' ').map(|t| t.parse().unwrap_or_else(|e| panic!("bad CHURN `{line}`: {e}"))).collect();
    (jit, Some(nums.try_into().unwrap_or_else(|v| panic!("CHURN arity: {v:?}"))))
}

/// Both backends: zero leaked allocations and `String`s over `iters` calls, and (WASM) linear
/// memory flat after the warm-up call.
fn assert_flat(src: &str, pair: &JitWasmPair, name: &str, n: i64, iters: u32) {
    let ([live, s0, s1], wasm) = return_churn(src, pair, name, n, iters);
    eprintln!("JIT {name}({n}) x {iters}: liveAllocations {live}, liveStrings {s0} -> {s1}");
    assert_eq!((live, s1), (0, s0), "JIT {name}({n}) x {iters}: leaked allocations or Strings");
    if let Some([warm, last, wlive, w0, w1]) = wasm {
        eprintln!("WASM {name}({n}) x {iters}: memory {warm} -> {last}, liveAllocations {wlive}, liveStrings {w0} -> {w1}");
        assert_eq!((last, wlive, w1), (warm, 0, w0), "WASM {name}({n}) x {iters}: memory grew or leaked");
    }
}

#[test]
fn returned_accumulator_releases_every_overwritten_string() {
    let pair = JitWasmPair::new(ACC_SAL);
    for n in [0, 1, 5, 100] {
        let want = "ab".repeat(usize::try_from(n).unwrap_or(0));
        assert_eq!(pair.assert_str_eq("joinN", &[n]), want, "joinN({n})");
    }
    assert_eq!(pair.assert_str_eq("seqDigits", &[8]), "89-0");
    for n in [1, 10, 100] {
        assert_flat(ACC_SAL, &pair, "wjoinN", n, 20);
    }
    assert_flat(ACC_SAL, &pair, "wseqDigits", 3, 20);
}

#[test]
fn returned_accumulator_never_frees_a_kept_parameter() {
    let pair = JitWasmPair::new(ACC_SAL);
    assert_eq!(pair.assert_str_eq("keepParam", &[4]), "p4xp4p4");
    assert_eq!(pair.assert_str_eq("keepParam", &[3]), "p3p3p3");
    for n in [3, 4] {
        assert_flat(ACC_SAL, &pair, "wkeepParam", n, 20);
    }
}

#[test]
fn encode_frame_loop_keeps_memory_flat() {
    let src = [ACC_SAL, FRAME_SAL].concat();
    let pair = JitWasmPair::new(&src);
    let first = pair.assert_str_eq("encodeFrame", &[2]);
    assert_eq!(first, r#"{"nodes":[{"label":"n0","key":"0k"},{"label":"n1","key":"1k"},],"keys":[key0,key1,]}"#);
    let total = pair.assert_i64_eq("frames", &[30]);
    assert!(total > 4 * 30 * 30, "frames(30) encodes every node: {total}");
    assert_flat(&src, &pair, "frames", 30, 20);
}
