//! WebAssembly / Cranelift AOT ABI, security and size regressions (stress P0-11, P0-16, P2-15,
//! P2-16), executed for real: Node.js drives the `.wasm` (raw exports and the `.wasm.mjs`
//! loader) and a forking C harness drives the Cranelift AOT object.
//!
//! * P0-11: a trap while a `Secret<Array<UInt8, 16>>` / `Secret<Int128>` frame is live (in the
//!   trapping function or a caller) leaves zero copies of the key in `memory`, rewinds `$sp`,
//!   and the instance keeps working.
//! * P0-16: overlapping `read` + `edit` views, NULL slice bases, wrapping or negative lengths,
//!   `List` handles and an `sret` aliasing an input trap cleanly in both backends (AOT: an
//!   `INTEGER_OVERFLOW` trap, never `SIGSEGV`) and leave the input bytes untouched.
//! * P2-15: the loader returns unsigned `UInt64` / `UInt32`, real `Bool`s and `BigInt`
//!   `Int128` results, rejects missing / zero `sret` pointers, and SAL exports named `then`,
//!   `liveAllocations` or `resetRuntime` neither make it thenable nor shadow its helpers.
//! * P2-16: `[v; N]` (N > 8) is one loop (`[7; 4000]` stays under 2 KiB), and shadow-stack
//!   exhaustion from deep recursion traps cleanly and rewinds `$sp` even through raw exports.

use sal_codegen::aot::link_c_harness;
use sal_codegen::{compile_module_object, compile_module_wasm};
use sal_core::ast::Module;
use std::path::PathBuf;
use std::process::Command;

fn checked(src: &str) -> Module {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    sal_core::check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    module
}

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_stress_wasm_{label}_{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn node_available() -> bool {
    Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Runs `body` in Node with `e` (raw exports of one instance), `loaded` (the `.wasm.mjs` loader
/// over a second instance), `mustTrap(label, fn)` and `findKey(memory, bytes)` in scope.
fn run_node(label: &str, src: &str, body: &str) {
    let artifact = compile_module_wasm(&checked(src)).unwrap_or_else(|e| panic!("{label}: compile wasm: {e}"));
    if !node_available() {
        eprintln!("{label}: node unavailable, skipped");
        return;
    }
    let dir = temp_dir(label);
    let (wasm, loader, runner) = (dir.join("m.wasm"), dir.join("l.mjs"), dir.join("r.mjs"));
    std::fs::write(&wasm, &artifact.bytes).expect("write wasm");
    std::fs::write(&loader, &artifact.js_loader).expect("write loader");
    let script = format!(
        "import fs from 'node:fs';\nimport {{ instantiateSal }} from 'file://{}';\n\
         const bytes = fs.readFileSync('{}');\n\
         const raw = WebAssembly.Module.imports(new WebAssembly.Module(bytes)).length === 0;\n\
         const e = raw ? (await WebAssembly.instantiate(bytes, {{}})).instance.exports : null;\n\
         const loaded = await instantiateSal(bytes);\n\
         function mustTrap(what, fn) {{\n  let ok = false;\n  try {{ fn(); }} catch (err) {{ ok = err instanceof WebAssembly.RuntimeError; }}\n  \
         if (!ok) throw new Error('expected a WASM trap: ' + what);\n}}\n\
         function findKey(memory, key) {{\n  const m = new Uint8Array(memory.buffer);\n  \
         outer: for (let i = 0; i + key.length <= m.length; i++) {{\n    \
         for (let j = 0; j < key.length; j++) if (m[i + j] !== key[j]) continue outer;\n    return i;\n  }}\n  return -1;\n}}\n\
         {body}\n",
        loader.display(),
        wasm.display()
    );
    std::fs::write(&runner, script).expect("write runner");
    let out = Command::new("node").arg(&runner).output().expect("run node");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out.status.success(), "{label}: node failed\nstdout: {}\nstderr: {}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
}

const KEY: [u8; 16] = [0x5A, 0xC3, 0x7E, 0x11, 0x9D, 0x42, 0xE8, 0x06, 0xB7, 0x3F, 0x81, 0xD4, 0x2C, 0x6B, 0xF0, 0x95];

fn key_literal() -> String {
    KEY.iter().map(|b| format!("{b} as UInt8")).collect::<Vec<_>>().join(", ")
}

/// `holdKey` traps (division by zero) in the frame holding the key; `outerKey` holds it while a
/// frameless callee traps; `wideKey` holds a `Secret<Int128>`; `plainKey` writes the same bytes
/// to a host `sret` buffer (the positive control proving `findKey` sees them).
fn secret_src() -> String {
    let key = key_literal();
    format!(
        "function holdKey(i: Int) returns Int\n  let k: Secret<Array<UInt8, 16>> = secret([{key}])\n  let _ = k\n  return 100 / i\nend\n\
         function divide(i: Int) returns Int\n  return 100 / i\nend\n\
         function outerKey(i: Int) returns Int\n  let k: Secret<Array<UInt8, 16>> = secret([{key}])\n  let _ = k\n  return divide(i) + 1\nend\n\
         function wideKey(a: Int, b: Int, i: Int) returns Int\n  let hi = (a as Int128) * 4294967296 * 4294967296\n  \
         let k = secret<Int128>(hi + (b as Int128))\n  let _ = k\n  return 100 / i\nend\n\
         function plainKey() returns Array<UInt8, 16>\n  return [{key}]\nend\n"
    )
}

#[test]
fn wasm_trap_zeroes_live_secret_frames_before_the_host_reads_memory() {
    let key = KEY.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let body = format!(
        "const key = [{key}];\n\
         e.plainKey(4096);\n\
         if (findKey(e.memory, key) !== 4096) throw new Error('positive control: key not found at 4096');\n\
         new Uint8Array(e.memory.buffer).fill(0, 4096, 4112);\n\
         for (const [what, run] of [['holdKey', () => e.holdKey(0n)], ['outerKey', () => e.outerKey(0n)]]) {{\n  \
           mustTrap(what, run);\n  const at = findKey(e.memory, key);\n  \
           if (at !== -1) throw new Error(what + ': secret key left in memory at ' + at);\n  \
           if (e.__sal_sp_get() !== 65536) throw new Error(what + ': $sp not rewound: ' + e.__sal_sp_get());\n}}\n\
         if (e.holdKey(5n) !== 20n || e.outerKey(4n) !== 26n) throw new Error('instance unusable after traps');\n\
         const a = 0x1122334455667788n, b = 0x0123456789abcdefn, v = (a << 64n) | b;\n\
         const wide = Array.from({{ length: 16 }}, (_, i) => Number((v >> BigInt(8 * i)) & 0xffn));\n\
         mustTrap('wideKey', () => e.wideKey(a, b, 0n));\n\
         if (findKey(e.memory, wide) !== -1) throw new Error('Secret<Int128> left in memory');\n\
         mustTrap('loader holdKey', () => loaded.holdKey(0));\n\
         if (findKey(loaded.memory, key) !== -1) throw new Error('loader: secret key left in memory');\n\
         if (loaded.holdKey(4) !== 25n) throw new Error('loader unusable after trap');"
    );
    run_node("trap_scrub", &secret_src(), &body);
}

/// Views shared by the WASM and AOT hostile-caller tests: a read slice next to an `edit`
/// array, a read record next to an `edit` record, and an aggregate result next to an input.
const VIEW_SRC: &str = "record Pair\n  a: Int\n  b: Int\nend\n\
function fill(xs: Slice<Int>, edit out: Array<Int, 4>) returns Int\n  for i in 0..4\n    arraySet(edit out, i, sliceGet(xs, i) + 1)\n  end\n  return sliceLength(xs)\nend\n\
function total(xs: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(xs)\n    t = t + sliceGet(xs, i)\n  end\n  return t\nend\n\
function copyIn(src: Pair, edit dst: Pair) returns Int\n  dst.a = src.b\n  dst.b = src.a\n  return dst.a + dst.b\nend\n\
function swapped(p: Pair) returns Pair\n  return Pair(a: p.b, b: p.a)\nend\n";

#[test]
fn wasm_exports_reject_hostile_views_without_touching_inputs() {
    let body = "const m = new BigInt64Array(e.memory.buffer);\n\
        const desc = (at, base, len, list) => { m[at / 8] = base; m[at / 8 + 1] = len; m[at / 8 + 2] = list; };\n\
        const input = () => { for (let i = 0; i < 4; i++) m[128 + i] = BigInt(10 * (i + 1)); };\n\
        input(); desc(2048, 1024n, 4n, 0n);\n\
        if (e.fill(2048, 3072) !== 4n || m[384] !== 11n || m[387] !== 41n) throw new Error('valid fill');\n\
        if (e.total(2048) !== 100n) throw new Error('valid total');\n\
        desc(2048, 1024n, 0n, 0n); if (e.total(2048) !== 0n) throw new Error('empty slice');\n\
        desc(2048, 0n, 0n, 0n); if (e.total(2048) !== 0n) throw new Error('empty NULL slice is fine');\n\
        const cases = [\n\
          ['read+edit overlap', () => { desc(2048, 1024n, 4n, 0n); return e.fill(2048, 1024); }],\n\
          ['partial overlap', () => { desc(2048, 1024n, 4n, 0n); return e.fill(2048, 1040); }],\n\
          ['edit over descriptor', () => { desc(2048, 1024n, 4n, 0n); return e.fill(2048, 2040); }],\n\
          ['NULL base', () => { desc(2048, 0n, 4n, 0n); return e.total(2048); }],\n\
          ['wrapping base', () => { desc(2048, (1n << 32n) + 1024n, 4n, 0n); return e.total(2048); }],\n\
          ['negative len', () => { desc(2048, 1024n, -1n, 0n); return e.total(2048); }],\n\
          ['past memory end', () => { desc(2048, 65520n, 4n, 0n); return e.total(2048); }],\n\
          ['List handle', () => { desc(2048, 1024n, 4n, 7n); return e.total(2048); }],\n\
          ['descriptor past end', () => e.total(65530)],\n\
          ['record read+edit alias', () => e.copyIn(4096, 4096)],\n\
          ['sret aliases input', () => e.swapped(4096, 4096)],\n\
        ];\n\
        for (const [what, run] of cases) {\n\
          input(); m[512] = 5n; m[513] = 6n;\n\
          mustTrap(what, run);\n\
          if (m[128] !== 10n || m[131] !== 40n) throw new Error(what + ': read-only input mutated');\n\
          if (m[512] !== 5n || m[513] !== 6n) throw new Error(what + ': record input mutated');\n\
        }\n\
        if (e.copyIn(4096, 4112) !== 11n || m[514] !== 6n) throw new Error('valid copyIn');\n\
        e.swapped(4096, 4128); if (m[516] !== 6n || m[517] !== 5n) throw new Error('valid swapped');";
    run_node("hostile_views", VIEW_SRC, body);
}

/// The forked child runs one call; a clean SAL trap is `SIGILL` (x86-64 `ud2`) or `SIGTRAP`
/// (AArch64 `brk`), an unchecked hostile pointer is `SIGSEGV` / `SIGBUS`.
const AOT_HARNESS: &str = r#"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/wait.h>
#include <unistd.h>
typedef struct { int64_t base; int64_t len; int64_t list; } SalSlice;
typedef struct { int64_t a; int64_t b; } Pair;
extern int64_t fill(const SalSlice *xs, int64_t *out);
extern int64_t total(const SalSlice *xs);
extern int64_t copyIn(const Pair *src, Pair *dst);
extern int64_t swapped(const Pair *p, Pair *out);
static int64_t buf[16];
static Pair pairs[3];
static void on_signal(int sig) { _exit(100 + sig); }
static int64_t run(int k) {
  SalSlice s = { (int64_t)(intptr_t)buf, 4, 0 };
  switch (k) {
    case 0: s.len = 4; return fill(&s, buf + 8) == 4 && buf[8] == 11 && total(&s) == 100 ? 0 : 1;
    case 1: return fill(&s, buf);
    case 2: return fill(&s, buf + 2);
    case 3: s.base = 0; return total(&s);
    case 4: s.base = (int64_t)UINTPTR_MAX - 8; return total(&s);
    case 5: s.len = -1; return total(&s);
    case 6: s.list = 7; return total(&s);
    case 7: return total((const SalSlice *)0);
    case 8: return copyIn(&pairs[0], &pairs[0]);
    case 9: return copyIn(&pairs[0], (Pair *)0);
    case 10: return swapped(&pairs[0], &pairs[0]);
    case 11: return copyIn(&pairs[0], &pairs[1]) == 11 && swapped(&pairs[0], &pairs[2]) == 0 && pairs[2].a == 6 ? 0 : 1;
    default: return 1;
  }
}
int main(void) {
  int bad = 0;
  for (int k = 0; k <= 11; k++) {
    for (int i = 0; i < 4; i++) buf[i] = 10 * (i + 1);
    pairs[0].a = 5; pairs[0].b = 6;
    pid_t pid = fork();
    if (pid == 0) {
      int sigs[] = { SIGILL, SIGTRAP, SIGSEGV, SIGBUS, SIGFPE, SIGABRT };
      for (int i = 0; i < 6; i++) signal(sigs[i], on_signal);
      _exit((int)run(k));
    }
    int status = 0;
    waitpid(pid, &status, 0);
    int code = WIFEXITED(status) ? WEXITSTATUS(status) : -1;
    int want_trap = k != 0 && k != 11;
    int clean_trap = code == 100 + SIGILL || code == 100 + SIGTRAP;
    if (want_trap ? !clean_trap : code != 0) { printf("case %d: exit %d\n", k, code); bad = 1; }
  }
  printf(bad ? "FAIL\n" : "OK\n");
  return bad;
}
"#;

#[test]
fn cranelift_aot_exports_reject_hostile_views_from_c() {
    let artifact = compile_module_object(&checked(VIEW_SRC)).expect("compile AOT object");
    let dir = temp_dir("aot_views");
    let (obj, exe) = (dir.join("views.o"), dir.join("views"));
    std::fs::write(&obj, &artifact.object_bytes).expect("write object");
    link_c_harness(&obj, AOT_HARNESS, &exe).expect("link C harness");
    let out = Command::new(&exe).output().expect("run harness");
    let _ = std::fs::remove_dir_all(&dir);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && stdout.contains("OK"), "AOT hostile views:\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
}

const BRIDGE_SRC: &str = "record Pair\n  a: Int\n  b: Int\nend\n\
function bigU(x: UInt64) returns UInt64\n  return x\nend\n\
function u32Max(x: UInt32) returns UInt32\n  return x\nend\n\
function isPos(x: Int) returns Bool\n  return x > 0\nend\n\
function wide(x: Int) returns Int128\n  return (x as Int128) * 4294967296 * 4294967296 + 5\nend\n\
function wideU(x: Int) returns UInt128\n  return (x as UInt128) * 4294967296 * 4294967296\nend\n\
function mk(a: Int, b: Int) returns Pair\n  return Pair(a: a, b: b)\nend\n\
function then(x: Int) returns Int\n  return x + 1\nend\n\
function liveAllocations() returns Int\n  return 42\nend\n\
function resetRuntime() returns Int\n  return 7\nend\n\
function decOk() returns Bool\n  return (0.1 as Decimal) + 0.2 == 0.3\nend\n";

#[test]
fn wasm_loader_returns_js_native_values_and_owns_its_keys() {
    let body = "if (typeof loaded.then !== 'undefined') throw new Error('loader result is thenable');\n\
        if (loaded.exports.then(1) !== 2n) throw new Error('then export via exports');\n\
        if (loaded.bigU(2n ** 64n - 1n) !== 2n ** 64n - 1n) throw new Error('UInt64 max: ' + loaded.bigU(2n ** 64n - 1n));\n\
        if (loaded.bigU(1n << 63n) !== 1n << 63n) throw new Error('UInt64 2^63 negative');\n\
        if (loaded.u32Max(4294967295) !== 4294967295) throw new Error('UInt32 max: ' + loaded.u32Max(4294967295));\n\
        if (loaded.isPos(3) !== true || loaded.isPos(-3) !== false) throw new Error('Bool is not a JS boolean');\n\
        if (loaded.decOk() !== true) throw new Error('decimal Bool');\n\
        if (loaded.wide(3) !== (3n << 64n) + 5n || loaded.wide(-2) !== -(2n << 64n) + 5n) throw new Error('Int128: ' + loaded.wide(-2));\n\
        if (loaded.wideU(7) !== 7n << 64n) throw new Error('UInt128');\n\
        for (let i = 0; i < 6000; i++) if (loaded.wide(i) !== (BigInt(i) << 64n) + 5n) throw new Error('wide buffer leaked at ' + i);\n\
        const m = new BigInt64Array(loaded.memory.buffer);\n\
        m[0] = 99n; m[1] = 98n;\n\
        for (const p of [undefined, 0, -8, 1.5, 65530, 'x']) {\n\
          let threw = false;\n\
          try { loaded.mk(1, 2, p); } catch (err) { threw = err instanceof RangeError; }\n\
          if (!threw) throw new Error('bad sret accepted: ' + p);\n\
        }\n\
        if (m[0] !== 99n || m[1] !== 98n) throw new Error('rejected sret wrote address 0');\n\
        loaded.mk(1, 2, 64); if (m[8] !== 1n || m[9] !== 2n) throw new Error('valid sret');\n\
        if (loaded.wide(9, 128) !== (9n << 64n) + 5n || m[17] !== 9n) throw new Error('explicit wide sret');\n\
        if (typeof loaded.liveAllocations() !== 'number') throw new Error('liveAllocations helper shadowed');\n\
        if (loaded.exports.liveAllocations() !== 42n) throw new Error('liveAllocations export');\n\
        if (loaded.resetRuntime() !== undefined || loaded.exports.resetRuntime() !== 7n) throw new Error('resetRuntime shadowed');\n\
        const again = await Promise.resolve(loaded);\n\
        if (again !== loaded) throw new Error('awaiting the loader changed it');";
    run_node("bridge", BRIDGE_SRC, body);
}

const REPEAT_SRC: &str = "record Pair\n  a: Int\n  b: Int\nend\n\
function big(i: Int) returns Int\n  let xs: Array<Int, 4000> = [7; 4000]\n  return arrayGet(xs, i)\nend\n\
function zeros(i: Int) returns Int\n  var xs: Array<Int, 4000> = [0; 4000]\n  arraySet(edit xs, 5, 9)\n  return arrayGet(xs, i)\nend\n\
function bytes(i: Int, v: Int) returns Int\n  requires v >= 0 and v < 256\n  let xs: Array<UInt8, 3000> = [v as UInt8; 3000]\n  return arrayGet(xs, i) as Int\nend\n\
function flags(i: Int) returns Bool\n  let xs = [true; 100]\n  return arrayGet(xs, i)\nend\n\
function pairs(x: Int) returns Int\n  let ps = [Pair(a: x, b: 2); 50]\n  var t = 0\n  for i in 0..50\n    t = t + arrayGet(ps, i).a * arrayGet(ps, i).b\n  end\n  return t\nend\n\
function deep(n: Int) returns Int\n  let pad = [n; 64]\n  if n <= 0\n    return arrayGet(pad, 0)\n  end\n  return deep(n - 1) + arrayGet(pad, 63) - n + 1\nend\n";

#[test]
fn wasm_repeat_literals_loop_and_deep_frames_trap_cleanly() {
    let module = checked(REPEAT_SRC);
    let wasm = compile_module_wasm(&module).expect("compile repeat module");
    assert!(wasm.bytes.len() < 2048, "`[v; N]` must loop, not unroll: {} bytes", wasm.bytes.len());
    let single = checked("function big(i: Int) returns Int\n  let xs: Array<Int, 4000> = [0; 4000]\n  return arrayGet(xs, i)\nend\n");
    let len = compile_module_wasm(&single).expect("compile [0; 4000]").bytes.len();
    assert!(len < 512, "`[0; 4000]` is {len} bytes");
    let body = "if (e.big(0n) !== 7n || e.big(3999n) !== 7n) throw new Error('[7; 4000]');\n\
        mustTrap('big oob', () => e.big(4000n));\n\
        if (e.zeros(5n) !== 9n || e.zeros(3999n) !== 0n) throw new Error('[0; 4000]');\n\
        if (e.bytes(2999n, 200n) !== 200n || e.bytes(0n, 7n) !== 7n) throw new Error('[v as UInt8; 3000]');\n\
        if (e.flags(99n) !== 1n) throw new Error('[true; 100]');\n\
        if (e.pairs(3n) !== 300n) throw new Error('[Pair; 50]');\n\
        if (e.deep(10n) !== 10n) throw new Error('deep(10) = ' + e.deep(10n));\n\
        for (let k = 0; k < 5; k++) {\n\
          mustTrap('shadow stack overflow ' + k, () => e.deep(1000n));\n\
          if (e.__sal_sp_get() !== 65536) throw new Error('raw $sp not rewound: ' + e.__sal_sp_get());\n\
        }\n\
        if (e.deep(20n) !== 20n) throw new Error('deep after overflow');\n\
        mustTrap('loader overflow', () => loaded.deep(1000));\n\
        if (loaded.deep(30) !== 30n || loaded.flags(0) !== true) throw new Error('loader after overflow');";
    run_node("repeat_deep", REPEAT_SRC, body);
}

/// V2 App 3 B1 / B2 / B3 fixtures over a 16-byte key (`secret` = the `Secret<..>` module, else a
/// byte-identical plain twin): `nestedCall` stages `mkKey` / `seal` results in unnamed frame
/// slots, `install` / `revoke` `arraySet` a `Slot` through a host `edit` buffer, `slotVar`
/// assigns `Slot::Revoked` over a live key, `retCase` returns a key through `sret`, and `f2i`
/// truncates a float while a key is live in its frame.
fn temps_src(secret: bool) -> String {
    let key = key_literal();
    let (ty, lit) = if secret { ("Secret<Array<UInt8, 16>>", format!("secret([{key}])")) } else { ("Array<UInt8, 16>", format!("[{key}]")) };
    format!(
        "record Sealed\n  gen: {ty}\n  pad: Int\nend\nchoice Slot\n  Revoked\n  Active(k: {ty})\nend\n\
         function mkKey(x: Int) returns {ty}\n  let _ = x\n  return {lit}\nend\n\
         function seal(k: {ty}) returns Sealed\n  return Sealed(gen: k, pad: 1)\nend\n\
         function consume(s: Sealed) returns Int\n  return s.pad + 1\nend\n\
         function nestedCall(x: Int) returns Int\n  return consume(seal(mkKey(x)))\nend\n\
         function install(edit s: Array<Slot, 2>, x: Int) returns Int\n  arraySet(edit s, 0, Slot::Active(k: mkKey(x)))\n  return 12\nend\n\
         function revoke(edit s: Array<Slot, 2>) returns Int\n  arraySet(edit s, 0, Slot::Revoked)\n  return 13\nend\n\
         function slotVar(x: Int) returns Int\n  var t = Slot::Active(k: mkKey(x))\n  t = Slot::Revoked\n  return match t\n    case Slot::Revoked\n      14\n    case Slot::Active(k)\n      15\n  end\nend\n\
         function keyBack(x: Int) returns {ty}\n  let k = mkKey(x)\n  return k\nend\n\
         function retCase(x: Int) returns Int\n  let k = keyBack(x)\n  let _ = k\n  return 3\nend\n\
         function f2i(x: Float, d: Int) returns Int\n  let k = mkKey(d)\n  let _ = k\n  return x as Int\nend\n"
    )
}

// @sace-calls temps_src
// @sace-calls run_node
/// V2 App 3 B1 / B2 / B3: after every normal return (unnamed call-result staging, `arraySet` of
/// `Slot::Revoked`, a secret assignment and an `sret` return) and after a NaN / out-of-range
/// float-to-int trap through a raw export, no copy of the key is left in `memory`. The plain
/// twin is the positive control: its frames keep the key, so the scan sees frame copies.
#[test]
fn wasm_secret_temporaries_array_slots_and_f2i_traps_leave_no_key() {
    let key = KEY.iter().map(u8::to_string).collect::<Vec<_>>().join(", ");
    let control = format!(
        "const key = [{key}];\n\
         if (e.nestedCall(1n) !== 2n) throw new Error('plain nestedCall');\n\
         if (findKey(e.memory, key) === -1) throw new Error('positive control: plain frames keep the key');"
    );
    run_node("secret_temps_plain", &temps_src(false), &control);
    let body = format!(
        "const key = [{key}];\n\
         const clean = (what) => {{ const at = findKey(e.memory, key); if (at !== -1) throw new Error(what + ': key left in memory at ' + at); }};\n\
         if (e.nestedCall(1n) !== 2n) throw new Error('nestedCall'); clean('B1 nestedCall');\n\
         new Uint8Array(e.memory.buffer).fill(0, 4096, 4160);\n\
         if (e.install(4096, 1n) !== 12n) throw new Error('install');\n\
         if (findKey(e.memory, key) !== 4097) throw new Error('install: the only key copy is the array slot, found ' + findKey(e.memory, key));\n\
         if (e.revoke(4096) !== 13n) throw new Error('revoke'); clean('B2 revoke');\n\
         if (e.slotVar(1n) !== 14n) throw new Error('slotVar'); clean('B2 slotVar');\n\
         if (e.retCase(1n) !== 3n) throw new Error('retCase'); clean('B1 retCase');\n\
         if (e.f2i(2.5, 1n) !== 2n || e.f2i(-7.9, 1n) !== -7n) throw new Error('f2i'); clean('f2i');\n\
         for (const [what, x] of [['NaN', NaN], ['1e300', 1e300], ['-1e19', -1e19], ['2^63', 9223372036854775808]]) {{\n  \
           mustTrap('f2i ' + what, () => e.f2i(x, 1n)); clean('B3 f2i ' + what);\n  \
           if (e.__sal_sp_get() !== 65536) throw new Error('f2i ' + what + ': $sp not rewound: ' + e.__sal_sp_get());\n}}\n\
         if (e.f2i(-9223372036854775808, 1n) !== -9223372036854775808n) throw new Error('f2i at Int.min');\n\
         if (e.nestedCall(1n) !== 2n) throw new Error('instance unusable after f2i traps');"
    );
    run_node("secret_temps", &temps_src(true), &body);
}
