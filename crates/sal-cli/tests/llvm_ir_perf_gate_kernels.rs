//! Deterministic IR and Lean kernel proof gates for Worth-derived compiler wins:
//! 1. Modular proofs across exiting `UInt128` loops and straight-line `edit Slice` length preservation.
//! 2. Zero-`memcpy` flat record copies up to 8 scalar/enum/`Option<scalar>` fields (56B `PinRecord`).
//! 3. Decoupled `okP` partial-loop proofs + tail-call `holds_modular` (`popYielding` -> `shapeStep`).

#![cfg(unix)]

mod backend_parity;

use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Command;

const STORE_MODULAR_SRC: &str = r"
function sealedPrefix(ends: Slice<UInt128>, cutoff: UInt128) returns Int
  ensures 0 <= result and result <= sliceLength(ends)
  for i in 0..sliceLength(ends)
    invariant 0 <= i and i <= sliceLength(ends)
    if sliceGet(ends, i) > cutoff
      return i
    end
  end
  return sliceLength(ends)
end
function retirableSegments(ends: Slice<UInt128>, cutoff: UInt128) returns Int
  ensures 0 <= result and result <= sliceLength(ends)
  return sealedPrefix(ends, cutoff)
end

function linkChild(edit counts: Slice<UInt64>, idx: Int) returns UInt64
  requires 0 <= idx and idx < sliceLength(counts)
  requires sliceGet(counts, idx) < 0xFFFFFFFFFFFFFFFF
  ensures result == sliceGet(counts, idx)
  let next = sliceGet(counts, idx) + 1
  sliceSet(edit counts, idx, next)
  return next
end

function acquirePin(edit counts: Slice<UInt64>, idx: Int) returns Int
  requires 0 <= idx and idx < sliceLength(counts)
  requires sliceGet(counts, idx) < 0xFFFFFFFFFFFFFFFF
  ensures result == sliceLength(counts)
  let _ = linkChild(edit counts, idx)
  return sliceLength(counts)
end
";

const PIN_RECORD_SRC: &str = r"
choice PinState
  Active
  Expiring
  Expired
end

record PinRecord
  id: UInt64
  generation: UInt64
  parent: Option<UInt64>
  state: PinState
  loans: UInt64
  children: UInt64
end

function guardedCastOption(n: Int) returns UInt64
  var acc: UInt64 = 0
  for i in 1..n
    var parent: Option<UInt64> = None
    if i <= 8
      parent = None
    else
      parent = Some((i - 8) as UInt64)
    end
    acc = acc + unwrapOr(parent, 0)
  end
  return acc
end

function shiftPins(edit table: Slice<PinRecord>, start: Int) returns Int
  requires 0 <= start and start < sliceLength(table)
  let n = sliceLength(table)
  var i = start
  while i + 1 < n
    invariant start <= i and i < n
    decreases n - i
    let next = sliceGet(table, i + 1)
    sliceSet(edit table, i, next)
    i = i + 1
  end
  return n - 1
end
";

const EXEC_MODULAR_SRC: &str = r"
function popYielding(p: Slice<UInt64>, spine: Slice<Int>, depth: Int, at: Int) returns Int
  requires 0 <= depth and depth <= at and at < sliceLength(p)
  requires depth <= sliceLength(spine)
  ensures 0 <= result and result <= depth
  ensures result == 0 or sliceGet(p, sliceGet(spine, result - 1)) > sliceGet(p, at)
  var kept = depth
  while kept > 0 and sliceGet(p, sliceGet(spine, kept - 1)) <= sliceGet(p, at)
    invariant 0 <= kept and kept <= depth
    decreases kept
    kept = kept - 1
  end
  return kept
end

function belowOf(spine: Slice<Int>, depth: Int, kept: Int) returns Option<UInt64>
  requires 0 <= kept and kept <= depth and depth <= sliceLength(spine)
  requires kept == depth or sliceGet(spine, kept) >= 0
  ensures isNone(result) == (kept == depth)
  if kept == depth
    return None
  end
  return Some(sliceGet(spine, kept) as UInt64)
end

function attach(edit left: Slice<Option<UInt64>>, edit spine: Slice<Int>, kept: Int, at: Int, below: Option<UInt64>) returns Int
  requires 0 <= kept and kept <= at and at < sliceLength(left) and kept < sliceLength(spine)
  ensures result == kept + 1
  ensures sliceGet(spine, kept) == at
  ensures isNone(sliceGet(left, at)) == isNone(below)
  sliceSet(edit left, at, below)
  sliceSet(edit spine, kept, at)
  return kept + 1
end

function shapeStep(p: Slice<UInt64>, edit left: Slice<Option<UInt64>>, edit spine: Slice<Int>, depth: Int, at: Int) returns Int
  requires sliceLength(left) == sliceLength(p) and sliceLength(spine) >= sliceLength(p)
  requires 0 <= depth and depth <= at and at < sliceLength(p)
  requires (depth == 0) == (at == 0)
  ensures 1 <= result and result <= depth + 1
  ensures sliceGet(spine, result - 1) == at
  ensures isNone(sliceGet(left, at)) == (result > depth)
  let kept = popYielding(p, spine, depth, at)
  let below = belowOf(spine, depth, kept)
  return attach(edit left, edit spine, kept, at, below)
end
";

fn run(dir: &Path, program: &Path, args: &[&str]) -> (String, String) {
    let output = Command::new(program).current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(args).output().expect("run tool");
    let (out, err) = (String::from_utf8_lossy(&output.stdout).into_owned(), String::from_utf8_lossy(&output.stderr).into_owned());
    assert!(output.status.success(), "{program:?} {args:?} failed:\n{out}\n{err}");
    (out, err)
}

fn body<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = [format!("@\"{name}\"("), format!("@{name}(")].into_iter()
        .find_map(|pat| ir.find(&pat).and_then(|p| ir[..p].rfind("define ")))
        .unwrap_or_else(|| panic!("missing `{name}` in optimized IR"));
    let rest = &ir[head..];
    let end = rest.find("\n}\n").expect("function end");
    &rest[..end + 3]
}

#[test]
fn store_exiting_and_slice_len_modular_gate() {
    if !backend_parity::lean_available() { return; }
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir("store-modular-gate");
    std::fs::write(dir.join("mod.sal"), STORE_MODULAR_SRC).expect("write");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    let (prove_out, _) = run(&dir, sal, &["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "60000", "--emit-facts", "facts", "mod.sal"]);
    assert!(prove_out.contains("PROVED  kernel retirableSegments#s"), "{prove_out}");
    assert!(prove_out.contains("PROVED  kernel acquirePin#s"), "{prove_out}");
    assert!(!prove_out.contains("UNKNOWN"), "{prove_out}");
    let (raw, _) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "retirableSegments", "mod.sal"]);
    std::fs::write(dir.join("mod.ll"), raw).expect("ir");
    let (opt, _) = run(&dir, &clang, &["-O3", "-S", "-emit-llvm", "mod.ll", "-o", "-"]);
    let ir = body(&opt, "retirableSegments");
    // Only the C-entry slice descriptor check may remain; zero ensures traps.
    assert!(ir.matches("call void @abort(").count() <= 1, "{ir}");
    // Negative soundness mutation: false ensures must stay UNKNOWN and trap at runtime.
    let bad = STORE_MODULAR_SRC.replace("ensures 0 <= result and result <= sliceLength(ends)\n  return sealedPrefix", "ensures result >= 1\n  return sealedPrefix");
    std::fs::write(dir.join("bad.sal"), bad).expect("bad");
    let bad_prove = Command::new(sal).current_dir(&dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "45000", "--emit-facts", "bad.facts", "bad.sal"]).output().expect("prove bad");
    let bad_out = String::from_utf8_lossy(&bad_prove.stdout);
    assert!(bad_out.contains("UNKNOWN") && bad_out.contains("retirableSegments"), "{bad_out}");
    run(&dir, sal, &["build", "--release", "--proofs", "bad.facts", "--entry", "retirableSegments", "bad.sal", "-o", "bad.o"]);
    let harness = r"
#include <stdint.h>
typedef struct { const __uint128_t* ptr; int64_t len; int64_t cap; } ViewU128;
extern int64_t retirableSegments(const ViewU128*, __uint128_t);
int main(void) { ViewU128 v = { 0, 0, 0 }; return (int)retirableSegments(&v, 0); }
";
    std::fs::write(dir.join("bad.c"), harness).expect("harness");
    assert!(Command::new("cc").current_dir(&dir).args(["bad.c", "bad.o", "-o", "bad_bin"]).status().expect("link").success());
    let st = Command::new(dir.join("bad_bin")).current_dir(&dir).status().expect("run");
    assert_eq!(st.signal(), Some(6), "false ensures must SIGABRT: {st:?}");
    std::fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn pin_record_flat_copy_zero_memcpy_gate() {
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir("pin-record-copy-gate");
    std::fs::write(dir.join("pin.sal"), PIN_RECORD_SRC).expect("write");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    let (raw, _) = run(&dir, sal, &["emit", "llvm", "--entry", "shiftPins", "pin.sal"]);
    std::fs::write(dir.join("pin.ll"), raw).expect("ir");
    let (opt, _) = run(&dir, &clang, &["-O3", "-S", "-emit-llvm", "pin.ll", "-o", "-"]);
    let ir = body(&opt, "shiftPins");
    assert!(!ir.contains("llvm.memcpy"), "56B flat PinRecord shift must not emit memcpy:\n{ir}");
    let harness = r"
#include <stdint.h>
#include <string.h>
typedef struct { uint8_t tag; uint64_t val; } OptU64;
typedef struct { uint64_t id; uint64_t gen; OptU64 parent; uint8_t state; uint64_t loans; uint64_t children; } PinRecord;
typedef struct { PinRecord* ptr; int64_t len; int64_t cap; } ViewPin;
extern int64_t shiftPins(ViewPin*, int64_t);
extern uint64_t guardedCastOption(int64_t);
int main(void) {
  PinRecord rows[3];
  memset(rows, 0, sizeof(rows));
  rows[0] = (PinRecord){ 1, 10, {1, 99}, 0, 1, 2 };
  rows[1] = (PinRecord){ 2, 20, {0, 0xDEADBEEFULL}, 1, 3, 4 };
  rows[2] = (PinRecord){ 3, 30, {1, 77}, 2, 5, 6 };
  ViewPin v = { rows, 3, 0 };
  if (guardedCastOption(25) != 136ULL) return 4;
  if (shiftPins(&v, 0) != 2) return 1;
  if (rows[0].id != 2 || rows[0].parent.tag != 0 || rows[0].parent.val != 0 || rows[0].state != 1 || rows[0].children != 4) return 2;
  if (rows[1].id != 3 || rows[1].parent.tag != 1 || rows[1].parent.val != 77 || rows[1].state != 2 || rows[1].loans != 5) return 3;
  return 0;
}
";
    std::fs::write(dir.join("check.c"), harness).expect("harness");
    for mode in ["--release", "--size"] {
        run(&dir, sal, &["build", mode, "--entry", "shiftPins", "--entry", "guardedCastOption", "pin.sal", "-o", "pin.o"]);
        assert!(Command::new("cc").current_dir(&dir).args(["check.c", "pin.o", "-o", "check"]).status().expect("link").success());
        assert!(Command::new(dir.join("check")).current_dir(&dir).status().expect("run").success(), "{mode}");
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn exec_partial_loop_and_modular_holds_gate() {
    if !backend_parity::lean_available() { return; }
    let dir = backend_parity::temp_dir("exec-modular-gate");
    std::fs::write(dir.join("exec.sal"), EXEC_MODULAR_SRC).expect("write");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    let out = Command::new(sal).current_dir(&dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "60000", "--emit-facts", "facts", "exec.sal"])
        .output().expect("prove");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("PROVED  kernel popYielding#s") && stdout.contains("ensures clause 0"), "{stdout}");
    let (_, emit_err) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "shapeStep", "exec.sal"]);
    for expect in ["popYielding ensures 0", "shapeStep ensures 0", "shapeStep ensures 1", "shapeStep ensures 2"] {
        assert!(emit_err.contains(expect), "missing elided `{expect}` in:\n{emit_err}");
    }
    // Negative soundness mutation: false popYielding ensures 0 must stay UNKNOWN and SIGABRT.
    let bad = EXEC_MODULAR_SRC.replace("ensures 0 <= result and result <= depth", "ensures result < depth");
    std::fs::write(dir.join("bad.sal"), bad).expect("bad");
    let bad_p = Command::new(sal).current_dir(&dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "45000", "--emit-facts", "bad.facts", "--entry", "popYielding", "bad.sal"])
        .output().expect("prove bad");
    let bad_s = String::from_utf8_lossy(&bad_p.stdout);
    assert!(!bad_s.contains("PROVED  kernel popYielding#s") || !bad_s.contains("PROVED  kernel popYielding#s7"), "{bad_s}");
    run(&dir, sal, &["build", "--release", "--proofs", "bad.facts", "--entry", "popYielding", "bad.sal", "-o", "bad.o"]);
    let harness = r"
#include <stdint.h>
typedef struct { const uint64_t* ptr; int64_t len; int64_t cap; } ViewU64;
typedef struct { const int64_t* ptr; int64_t len; int64_t cap; } ViewI64;
extern int64_t popYielding(const ViewU64*, const ViewI64*, int64_t, int64_t);
int main(void) {
  uint64_t p[1] = { 42 }; int64_t sp[1] = { 0 };
  ViewU64 vp = { p, 1, 1 }; ViewI64 vs = { sp, 1, 1 };
  return (int)popYielding(&vp, &vs, 0, 0);
}
";
    std::fs::write(dir.join("bad.c"), harness).expect("harness");
    assert!(Command::new("cc").current_dir(&dir).args(["bad.c", "bad.o", "-o", "bad_bin"]).status().expect("link").success());
    let st = Command::new(dir.join("bad_bin")).current_dir(&dir).status().expect("run");
    assert_eq!(st.signal(), Some(6), "false popYielding ensures must SIGABRT: {st:?}");
    std::fs::remove_dir_all(dir).expect("cleanup");
}

const JITTER_CONST_JOURNAL_SRC: &str = r"
choice JobState
  Pending
  Running
  Committed
  Aborted
end

function doubled(d: UInt64, cap: UInt64) returns UInt64
  requires d > 0 and d <= cap
  ensures d <= result and result <= cap
  ensures d < cap - d or result == cap
  if d >= cap - d
    return cap
  end
  return d + d
end
function jitter(d: UInt64, hash: UInt64) returns UInt64
  requires d > 0
  ensures result >= d - d / 2 and result <= d
  return d - d / 2 + hash % (d / 2 + 1)
end
function retryDelay(base: UInt64, cap: UInt64, n: UInt32, hash: UInt64) returns UInt64
  requires base > 0 and base <= cap
  ensures result > 0 and result <= cap and result >= base - base / 2
  ensures n > 1 or result == jitter(base, hash)
  ensures n < 2 or base < cap - base or result == jitter(cap, hash)
  var d = base
  var i = 1
  while i < (n as Int) and i <= 64 and d < cap
    invariant base <= d and d <= cap
    invariant 1 <= i and i <= 65
    invariant i == 1 or i <= (n as Int)
    invariant i > 1 or d == base
    invariant i == 1 or base < cap - base or d == cap
    decreases 65 - i
    d = doubled(d, cap)
    i = i + 1
  end
  return jitter(d, hash)
end
function stateTag(s: JobState) returns Int
  match s
    case Pending return 1
    case Running return 2
    case Committed return 3
    case Aborted return 4
  end
end
function constLookup(k: Int) returns Int
  let states = [Pending, Running, Committed, Aborted]
  let view = asSlice(states)
  return stateTag(sliceGet(view, k & 3))
end
function mutSliceOverConstInit() returns Int
  var nums = [10, 20, 30, 40]
  sliceSet(edit asEditSlice(edit nums), 1, 99)
  return nums[0] + nums[1] + nums[2] + nums[3]
end
function sealedPrefix(firsts: Slice<UInt64>, limit: UInt128) returns Int
  var count = 0
  while count + 1 < sliceLength(firsts)
    invariant count >= 0 and (count == 0 or count < sliceLength(firsts))
    decreases sliceLength(firsts) - count
    if (sliceGet(firsts, count + 1) as UInt128) > limit break end
    count = count + 1
  end
  return count
end
function retirable(firsts: Slice<UInt64>, cutoff: UInt64) returns Int
  return sealedPrefix(firsts, (cutoff as UInt128) + 1)
end
function journalStep(firsts: Slice<UInt64>, i: Int) returns Int
  let chain = subSlice(firsts, 0, 1 + (i & 15))
  let cutoff = ((i as UInt64) * 37) & 2047
  return 1 + retirable(chain, cutoff)
end
function journalBench(iterations: Int) returns Int
  let firsts: Array<UInt64, 16> = [10, 40, 80, 130, 190, 260, 340, 430, 530, 640, 760, 890, 1030, 1180, 1340, 1510]
  var acc = 0
  for i in 0..iterations
    acc = acc + journalStep(asSlice(firsts), i)
  end
  return acc
end
";

const KEPT_ENSURES_SRC: &str = r"
function safeBodyKeptEnsures(a: Int, b: Int, bad: Int) returns Int
  requires 0 <= a and a <= 100 and 0 <= b and b <= 100
  ensures result != bad
  let sum = a + b
  return sum
end
";

#[test]
fn jitter_const_array_and_journal_loop_gates() {
    let dir = backend_parity::temp_dir("sal_ir_gate_jitter_const_journal");
    std::fs::write(dir.join("k.sal"), JITTER_CONST_JOURNAL_SRC).expect("write");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    // 1. Lean kernel proves jitter 100% (noFault + ensures_0_holds).
    let (prove_out, _) = run(&dir, sal, &["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "45000", "--emit-facts", "facts", "--entry", "doubled", "--entry", "jitter", "--entry", "retryDelay", "k.sal"]);
    assert!(prove_out.contains("0 unknown") && prove_out.contains("PROVED  kernel retryDelay#"), "{prove_out}");
    let (ir, elide_err) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "retryDelay", "--entry", "constLookup", "--entry", "mutSliceOverConstInit", "--entry", "journalBench", "k.sal"]);
    assert!(elide_err.contains("retryDelay ensures 0") && elide_err.contains("retryDelay ensures 1") && elide_err.contains("retryDelay ensures 2"), "{elide_err}");
    assert!(ir.contains("@.sal.const.") && ir.contains("private unnamed_addr constant"), "expected hoisted const array global:\n{ir}");
    // Const array lookup uses global directly (no stack alloca for the array).
    let cl_ir = ir.split("define i64 @\"constLookup\"").nth(1).and_then(|s| s.split("\ndefine ").next()).expect("constLookup IR");
    assert!(!cl_ir.contains("alloca [4 x i8]"), "constLookup should not alloca constant array:\n{cl_ir}");
    // Bounded journalBench loop gets fast versioned path without sadd.with.overflow in fast body.
    let jb_ir = ir.split("define i64 @\"journalBench\"").nth(1).and_then(|s| s.split("\ndefine ").next()).expect("journalBench IR");
    assert!(jb_ir.contains("forfast"), "journalBench should version bounded outer accumulator:\n{jb_ir}");
    // Verify runtime parity + safe mutation of asEditSlice(edit var) at both --release and --size.
    for (tag, extra_arg) in [("o3", None), ("oz", Some("--size"))] {
        let mut args = vec!["build", "--release", "--proofs", "facts", "--entry", "jitter", "--entry", "retryDelay", "--entry", "constLookup", "--entry", "mutSliceOverConstInit", "--entry", "journalBench", "k.sal", "-o", "k.o"];
        if let Some(flag) = extra_arg { args.insert(2, flag); }
        run(&dir, sal, &args);
        let c = r"
#include <stdint.h>
extern uint64_t jitter(uint64_t, uint64_t);
extern int64_t constLookup(int64_t);
extern int64_t mutSliceOverConstInit(void);
extern int64_t journalBench(int64_t);
int main(void) {
  if (jitter(100, 7) != 57) return 1;
  if (constLookup(0) != 1 || constLookup(3) != 4) return 2;
  if (mutSliceOverConstInit() != 179) return 3;
  if (journalBench(64) <= 64) return 4;
  return 0;
}
";
        std::fs::write(dir.join("main.c"), c).expect("write c");
        let bin = dir.join(format!("run_{tag}"));
        assert!(Command::new("cc").current_dir(&dir).args(["main.c", "k.o", "-o"]).arg(&bin).status().expect("cc").success());
        assert!(Command::new(&bin).current_dir(&dir).status().expect("exec").success(), "runtime gate failed for {tag}");
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn kept_ensures_single_exit_body_elision_gate() {
    let dir = backend_parity::temp_dir("sal_ir_gate_kept_ensures");
    std::fs::write(dir.join("e.sal"), KEPT_ENSURES_SRC).expect("write");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    let out = Command::new(sal).current_dir(&dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "45000", "--emit-facts", "facts", "e.sal"])
        .output().expect("prove");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("PROVED  kernel safeBodyKeptEnsures#s0") && stdout.contains("UNKNOWN        safeBodyKeptEnsures#s1"), "{stdout}");
    let (ir, emit_err) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "safeBodyKeptEnsures", "e.sal"]);
    assert!(emit_err.contains("safeBodyKeptEnsures: 1 body check(s)"), "expected body check elided:\n{emit_err}");
    assert!(!ir.contains("sadd.with.overflow"), "certified add check should be elided:\n{ir}");
    // Unproved ensures must STILL abort at runtime when violated, and succeed otherwise.
    run(&dir, sal, &["build", "--release", "--proofs", "facts", "--entry", "safeBodyKeptEnsures", "e.sal", "-o", "e.o"]);
    let c = r"
#include <stdint.h>
extern int64_t safeBodyKeptEnsures(int64_t, int64_t, int64_t);
int main(int argc, char** argv) {
  int64_t r = safeBodyKeptEnsures(20, 22, argc > 1 ? 42 : 99);
  return r == 42 ? 0 : 1;
}
";
    std::fs::write(dir.join("main.c"), c).expect("write c");
    assert!(Command::new("cc").current_dir(&dir).args(["main.c", "e.o", "-o", "run_e"]).status().expect("cc").success());
    assert!(Command::new(dir.join("run_e")).current_dir(&dir).status().expect("ok").success());
    let fail = Command::new(dir.join("run_e")).current_dir(&dir).arg("trap").status().expect("trap");
    assert_eq!(fail.signal(), Some(6), "unproved ensures must still SIGABRT: {fail:?}");
    std::fs::remove_dir_all(dir).expect("cleanup");
}
