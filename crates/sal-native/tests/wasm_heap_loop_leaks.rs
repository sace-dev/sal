//! Loop-local call results and parameter-seeded accumulators release every dead handle
//! (Cranelift JIT and WASM), without ever freeing a handle a live local or the caller still holds.
//!
//! Leak 1: a user-call result joined the alias group of its handle arguments, so `let frame =
//! renderOnce(xs)` in a loop leaked one `String` per iteration whenever `xs` outlived the loop
//! (a local declared before it, or a parameter). A callee whose returned value never carries a
//! handle of its arguments now returns a fresh value, and a loop-local member of a group whose
//! only longer-lived member is one plain handle (`keepFirst(outer, fresh)`) is released with that
//! handle as `keep`, so `outer` survives the loop.
//!
//! Leak 2: `var out = seed; for .. out = stringConcat(out, ..) end; return out` leaked every
//! intermediate: the parameter pinned the group. An overwrite by a fresh value now releases the
//! old one with the parameter as `keep`, so `seed` itself is never freed.

mod common;

use common::wasm_parity::JitWasmPair;
use common::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin};
use sal_native::compile_module_wasm;
use sal_native::runtime::{sal_rt_live_allocations, sal_rt_live_strings};

const BASE_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int

function liveNow(n: Int) returns Int effects [alloc]
  return sal_rt_live_allocations()
end

function digit(d: Int) returns String effects [alloc]
  return stringSlice("0123456789", d, d + 1)
end
"#;

/// Leak 1a: `renderOnce(xs: List<String>) -> String` called in a loop, `xs` declared inside the
/// loop, before it, or a parameter.
const RENDER_SAL: &str = r#"
function renderOnce(items: List<String>) returns String effects [alloc]
  var out = ""
  for i in 0..listLength(items)
    out = stringConcat(out, listGet(items, i))
  end
  return out
end

function renderInner(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let xs: List<String> = listNew()
    listPush(xs, stringConcat("a", digit(i % 10)))
    let frame = renderOnce(xs)
    total = total + stringLength(frame)
  end
  return total
end

function renderOuter(n: Int) returns Int effects [alloc]
  let xs: List<String> = listNew()
  listPush(xs, stringConcat("a", digit(n % 10)))
  listPush(xs, "bc")
  var total = 0
  for i in 0..n
    let frame = renderOnce(xs)
    total = total + stringLength(frame)
  end
  return total
end

function renderParam(xs: List<String>, n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let frame = renderOnce(xs)
    total = total + stringLength(frame)
  end
  return total
end

function wrenderParam(n: Int) returns Int effects [alloc]
  let xs: List<String> = listNew()
  listPush(xs, stringConcat("p", digit(n % 10)))
  return renderParam(xs, n)
end
"#;

/// Leak 1b: an `encodeFrame`-like function over a record holding a `List` of records with
/// `String` fields, called in a loop on a local and on a parameter.
const FRAME_SAL: &str = r#"
record Cell
  label: String
  key: String
end

record Frame
  title: String
  cells: List<Cell>
end

function encodeCells(f: Frame) returns String effects [alloc]
  var out = stringConcat("[", f.title)
  for i in 0..listLength(f.cells)
    let c = listGet(f.cells, i)
    out = stringConcat(stringConcat(out, c.label), c.key)
  end
  out = stringConcat(out, "]")
  return out
end

function makeFrame(n: Int) returns Frame effects [alloc]
  let cells: List<Cell> = listNew()
  for i in 0..3
    listPush(cells, Cell(label: stringConcat("l", digit(i)), key: stringConcat("k", digit((i + n) % 10))))
  end
  return Frame(title: stringConcat("t", digit(n % 10)), cells: cells)
end

function frameLocal(n: Int) returns Int effects [alloc]
  let f = makeFrame(n)
  var total = 0
  for k in 0..n
    let frame = encodeCells(f)
    total = total + stringLength(frame)
  end
  return total
end

function frameParam(f: Frame, n: Int) returns Int effects [alloc]
  var total = 0
  for k in 0..n
    let frame = encodeCells(f)
    total = total + stringLength(frame)
  end
  return total
end

function wframeParam(n: Int) returns Int effects [alloc]
  let f = makeFrame(n)
  return frameParam(f, n)
end

function frameText(n: Int) returns String effects [alloc]
  let f = makeFrame(n)
  var last = ""
  for k in 0..3
    let frame = encodeCells(f)
    last = stringConcat(frame, digit(k))
  end
  return stringConcat(last, f.title)
end
"#;

/// Leak 1c (safety): a callee that may hand back one of its arguments, in a loop next to a
/// handle that lives on after the loop.
const KEEP_SAL: &str = r#"
function keepFirst(a: String, b: String) returns String effects [alloc]
  return a
end

function keepSecond(a: String, b: String) returns String effects [alloc]
  return b
end

function keepText(n: Int) returns String effects [alloc]
  let outer = stringConcat("outer", digit(n % 10))
  var total = 0
  for i in 0..n
    let fresh = stringConcat("f", digit(i % 10))
    let r = keepFirst(outer, fresh)
    let s = keepSecond(outer, fresh)
    total = total + stringLength(r) + stringLength(s)
  end
  return stringConcat(stringConcat(outer, "/"), digit(total % 10))
end

function wkeepText(n: Int) returns Int effects [alloc]
  return stringLength(keepText(n))
end

function carryText(n: Int) returns String effects [alloc]
  var acc = stringConcat("s", digit(n % 10))
  for i in 0..n
    let fresh = stringConcat(acc, digit(i % 10))
    let r = keepSecond(acc, fresh)
    acc = r
  end
  return acc
end
"#;

/// Leak 2: a parameter-seeded accumulator, overwritten in a loop or under a condition.
const SEED_SAL: &str = r#"
function appendN(seed: String, n: Int) returns String effects [alloc]
  var out = seed
  for i in 0..n
    out = stringConcat(out, "x")
  end
  return out
end

function seedText(n: Int) returns String effects [alloc]
  let seed = stringConcat("s", digit(n % 10))
  var total = 0
  for j in 0..20
    let r = appendN(seed, n)
    total = total + stringLength(r)
  end
  let last = appendN(seed, n % 3)
  return stringConcat(stringConcat(stringConcat(last, "|"), seed), digit(total % 10))
end

function wseedText(n: Int) returns Int effects [alloc]
  return stringLength(seedText(n))
end

function maybeBang(seed: String, flag: Bool) returns String effects [alloc]
  var out = seed
  if flag
    out = stringConcat(out, "!")
  end
  return out
end

function bangText(n: Int) returns String effects [alloc]
  let seed = stringConcat("s", digit(n % 10))
  let a = maybeBang(seed, n % 2 == 0)
  let b = maybeBang(seed, false)
  let c = maybeBang(seed, true)
  return stringConcat(stringConcat(stringConcat(a, b), c), seed)
end

function wbangText(n: Int) returns Int effects [alloc]
  return stringLength(bangText(n))
end
"#;

fn src(parts: &[&str]) -> String {
    std::iter::once(BASE_SAL).chain(parts.iter().copied()).collect()
}

/// `[live_allocations, live_strings after the first call, after the last]` on the JIT, then
/// `[memory after the warm-up call, memory at the end, live_allocations, live_strings first,
/// live_strings last]` in Node (`None` without it), over `iters` calls of `name(n)`.
fn churn(src: &str, pair: &JitWasmPair, name: &str, n: i64, iters: u32) -> ([i64; 3], Option<[i64; 5]>) {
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
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM loop leak churn");
    let line = out.lines().find_map(|l| l.strip_prefix("CHURN ")).unwrap_or_else(|| panic!("no CHURN line: {out}"));
    let nums: Vec<i64> = line.split(' ').map(|t| t.parse().unwrap_or_else(|e| panic!("bad CHURN `{line}`: {e}"))).collect();
    (jit, Some(nums.try_into().unwrap_or_else(|v| panic!("CHURN arity: {v:?}"))))
}

/// Both backends: zero leaked allocations and `String`s over `iters` calls, and (WASM) linear
/// memory flat after the warm-up call.
fn assert_flat(src: &str, pair: &JitWasmPair, name: &str, n: i64, iters: u32) {
    let ([live, s0, s1], wasm) = churn(src, pair, name, n, iters);
    eprintln!("JIT {name}({n}) x {iters}: liveAllocations {live}, liveStrings {s0} -> {s1}");
    let wasm_line = wasm.map(|[warm, last, wlive, w0, w1]| {
        eprintln!("WASM {name}({n}) x {iters}: memory {warm} -> {last}, liveAllocations {wlive}, liveStrings {w0} -> {w1}");
        (last - warm, wlive, w1 - w0)
    });
    assert_eq!((live, s1 - s0), (0, 0), "JIT {name}({n}) x {iters}: leaked allocations or Strings");
    if let Some(got) = wasm_line {
        assert_eq!(got, (0, 0, 0), "WASM {name}({n}) x {iters}: (memory growth, liveAllocations, leaked Strings)");
    }
}

#[test]
fn loop_local_render_result_is_released() {
    let s = src(&[RENDER_SAL]);
    let pair = JitWasmPair::new(&s);
    assert_eq!(pair.assert_i64_eq("renderInner", &[50]), 100);
    assert_eq!(pair.assert_i64_eq("renderOuter", &[50]), 200);
    assert_eq!(pair.assert_i64_eq("wrenderParam", &[50]), 100);
    for name in ["renderInner", "renderOuter", "wrenderParam"] {
        assert_flat(&s, &pair, name, 50, 5);
    }
}

#[test]
fn loop_local_encode_frame_result_is_released() {
    let s = src(&[FRAME_SAL]);
    let pair = JitWasmPair::new(&s);
    assert_eq!(pair.assert_str_eq("frameText", &[4]), "[t4l0k4l1k5l2k6]2t4");
    assert_eq!(pair.assert_i64_eq("frameLocal", &[50]), 50 * 16);
    assert_eq!(pair.assert_i64_eq("wframeParam", &[50]), 50 * 16);
    for name in ["frameLocal", "wframeParam"] {
        assert_flat(&s, &pair, name, 50, 5);
    }
}

#[test]
fn loop_call_returning_an_argument_never_frees_the_outer_handle() {
    let s = src(&[KEEP_SAL]);
    let pair = JitWasmPair::new(&s);
    for n in [0, 1, 7, 50] {
        let total = n * 8;
        assert_eq!(pair.assert_str_eq("keepText", &[n]), format!("outer{}/{}", n % 10, total % 10), "keepText({n})");
    }
    assert_eq!(pair.assert_str_eq("carryText", &[3]), "s3012");
    assert_eq!(pair.assert_str_eq("carryText", &[0]), "s0");
    assert_flat(&s, &pair, "wkeepText", 50, 5);
}

#[test]
fn param_seeded_accumulator_frees_intermediates_but_never_the_seed() {
    let s = src(&[SEED_SAL]);
    let pair = JitWasmPair::new(&s);
    for n in [0_i64, 1, 5, 50] {
        let len = 2 + usize::try_from(n).unwrap_or(0);
        let last = format!("s{}{}", n % 10, "x".repeat(usize::try_from(n % 3).unwrap_or(0)));
        let want = format!("{last}|s{}{}", n % 10, (20 * len) % 10);
        assert_eq!(pair.assert_str_eq("seedText", &[n]), want, "seedText({n})");
    }
    assert_flat(&s, &pair, "wseedText", 50, 20);
    assert_flat(&s, &pair, "wseedText", 0, 20);
}

#[test]
fn param_seeded_conditional_overwrite_never_frees_the_seed() {
    let s = src(&[SEED_SAL]);
    let pair = JitWasmPair::new(&s);
    assert_eq!(pair.assert_str_eq("bangText", &[4]), "s4!s4s4!s4");
    assert_eq!(pair.assert_str_eq("bangText", &[3]), "s3s3s3!s3");
    for n in [3, 4] {
        assert_flat(&s, &pair, "wbangText", n, 20);
    }
}
