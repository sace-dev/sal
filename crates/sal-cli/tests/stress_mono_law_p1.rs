//! Stress-test Wave 4A regressions (monomorphizer and `law` P1s), end to end through `sal`:
//! - P1-01: loops, `forall` and array `==` inside a `law` call the JIT-only `$sal_law_step`
//!   trampoline (not an `RT_MANIFEST` runtime symbol), so `sal test` compiles and runs them,
//!   and a runaway loop still exhausts the per-case step budget instead of hanging.
//! - P1-02: `hash()` of `Int128` / `UInt128` (bare or inside records) never traps over the
//!   whole range, and in-range values keep their `Int64` / `UInt64` word stream.
//! - P1-03: `let R(f: x) = take r` on a generic record survives the second monomorphization
//!   of `sal test` and `sal emit lean`.
//! - P1-04: records / choices reachable only through container type arguments (`Queue<R>`,
//!   `Map<K, R>`, a record field holding `List<R>`) survive tree-shaking.
//! - P1-18: a never-reassigned `var g = <edit closure>` and a call under a binding that
//!   shadows the captured local stay static calls updating the captured local.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static P1_SEQ: AtomicU64 = AtomicU64::new(0);

struct P1Dir(PathBuf);

impl Drop for P1Dir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn p1_write(tag: &str, src: &str) -> (P1Dir, PathBuf) {
    let n = P1_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_p1_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    let file = dir.join(format!("{tag}.sal"));
    fs::write(&file, src).expect("write .sal source");
    (P1Dir(dir), file)
}

/// `sal <args..>` with the source file last: (success, stdout + stderr).
fn p1_sal(args: &[&str], file: &Path) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).arg(file).output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out.status.success(), text)
}

/// `sal test --no-prop-cache` must pass every test and law.
fn p1_test_passes(tag: &str, src: &str) -> String {
    let (_dir, file) = p1_write(tag, src);
    let (ok, text) = p1_sal(&["test", "--no-prop-cache"], &file);
    assert!(ok, "{tag}: sal test failed:\n{text}");
    assert!(!text.contains("FAIL") && !text.contains("error"), "{tag}:\n{text}");
    text
}

/// `sal run <file> <entry> <args..>`'s printed result.
fn p1_run(src_file: &Path, entry: &str, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("run").arg(src_file).arg(entry).args(args).output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "sal run {entry} {args:?} failed:\n{text}");
    let line = text.lines().find(|l| l.starts_with(&format!("{entry}("))).unwrap_or_default();
    line.rsplit(" = ").next().unwrap_or_default().trim().to_string()
}

const LAW_LOOP: &str = "function spin(x: UInt32) returns UInt32\n  let mut c = x\n  for k in 0..4\n    c = c ^ 1\n  end\n  return c\nend\n\n\
law spinTwice(x: UInt32)\n  ensures spin(x) == x\nend\n";

const LAW_FORALL: &str = "function ramp(b: UInt64) returns Array<UInt64, 4>\n  return [b, b + 1, b + 2, b + 3]\nend\n\n\
law rampSorted(b: UInt16)\n  let xs = ramp(b as UInt64)\n  ensures forall i in 1..4 => xs[i - 1] < xs[i]\nend\n";

const LAW_ARRAY_EQ: &str = "function swapArr(a: Array<Int, 3>, i: Int, j: Int) returns Array<Int, 3>\n  let mut c = a\n  let t = arrayGet(c, i)\n\
  arraySet(edit c, i, arrayGet(c, j))\n  arraySet(edit c, j, t)\n  return c\nend\n\n\
law arraySwapIsInvolution(x: Int16, y: Int16, i: UInt8, j: UInt8)\n  let a = [x as Int, y as Int, 7]\n\
  let s = swapArr(a, (i % 3) as Int, (j % 3) as Int)\n  ensures swapArr(s, (i % 3) as Int, (j % 3) as Int) == a\n  proof tested\nend\n\n\
test \"unit test still fine\"\n  assertEq(arrayGet(swapArr([1, 2, 3], 0, 2), 0), 3)\nend\n";

const LAW_RUNAWAY: &str = "function long(x: UInt8) returns Int\n  let mut c = 0\n  for k in 0..2000000000\n    c = c ^ 1\n  end\n  return c + (x as Int)\nend\n\n\
law longIsFinite(x: UInt8)\n  ensures long(x) >= 0\nend\n";

#[test]
fn p1_01_law_loops_forall_and_array_eq_run_in_sal_test() {
    for (tag, src, law) in [("loop", LAW_LOOP, "spinTwice"), ("forall", LAW_FORALL, "rampSorted"), ("arreq", LAW_ARRAY_EQ, "arraySwapIsInvolution")] {
        let text = p1_test_passes(tag, src);
        assert!(text.contains(&format!("PASS law   {law} (1000 cases")), "{tag}:\n{text}");
        assert!(!text.contains("$sal_law_step"), "{tag}:\n{text}");
    }
}

#[test]
fn p1_01_runaway_law_loop_exhausts_the_step_budget() {
    let (_dir, file) = p1_write("runaway", LAW_RUNAWAY);
    let start = std::time::Instant::now();
    let (_, text) = p1_sal(&["test", "--no-prop-cache"], &file);
    assert!(start.elapsed().as_secs() < 30, "budget not enforced:\n{text}");
    assert!(text.contains("longIsFinite") && !text.contains("codegen error"), "{text}");
    assert!(text.contains("SKIP law   longIsFinite: case iteration budget exceeded"), "{text}");
}

const HASH_WIDE: &str = "record Pad\n  a: UInt8\n  d: UInt128\nend\n\n\
function hashU128(k: Int) returns Int\n  let two64: UInt128 = 18446744073709551616\n  let h = hash(two64 * (k as UInt128))\n  return (h % 1000) as Int\nend\n\n\
function hashI128(k: Int) returns Int\n  let h = hash(Int128::MIN + (k as Int128))\n  return (h % 1000) as Int\nend\n\n\
function hashPadKey(k: Int) returns Int\n  let h = hash(Pad(a: 1, d: (k as UInt128) * 9223372036854775808))\n  return (h % 1000) as Int\nend\n\n\
function extremes(k: Int) returns Int\n  let a = hash(UInt128::MAX) % 7\n  let b = hash(Int128::MAX) % 7\n  let c = hash(Int128::MIN) % 7\n\
  let d = hash(-18446744073709551617 as Int128) % 7\n  return (a + b + c + d) as Int + k\nend\n\n\
function sameAsNarrow(k: Int) returns Int\n  let u: UInt64 = 18446744073709551615 - (k as UInt64)\n  let s: Int = -9223372036854775807 + k\n\
  let ok = hash(u as UInt128) == hash(u) and hash(s as Int128) == hash(s) and hash(k as UInt128) == hash(k)\n  return if ok\n    1\n  else\n    0\n  end\nend\n\n\
function distinctWords(k: Int) returns Int\n  let lo: UInt128 = 18446744073709551616\n  let hi = lo * 4294967296\n  return if hash(lo + (k as UInt128)) != hash(hi + (k as UInt128))\n    1\n  else\n    0\n  end\nend\n\n\
law hashIsTotal(k: UInt16)\n  ensures hash((k as UInt128) * 18446744073709551616) == hash((k as UInt128) * 18446744073709551616)\n  proof tested\nend\n";

#[test]
fn p1_02_hash_of_128_bit_values_never_traps() {
    p1_test_passes("hash128", HASH_WIDE);
    let (_dir, file) = p1_write("hash128run", HASH_WIDE);
    for (entry, arg) in [("hashU128", "1"), ("hashU128", "65535"), ("hashI128", "1"), ("hashPadKey", "3"), ("extremes", "0")] {
        let got = p1_run(&file, entry, &[arg]);
        assert!(got.parse::<i64>().is_ok(), "{entry}({arg}) = {got}");
    }
    assert_eq!(p1_run(&file, "hashU128", &["0"]), "411", "in-range hashes must not change");
    assert_eq!(p1_run(&file, "sameAsNarrow", &["3"]), "1");
    assert_eq!(p1_run(&file, "distinctWords", &["5"]), "1");
}

const GENERIC_DESTRUCTURE: &str = "must record Cell<a>\n  val: a\nend\n\nrecord Duo<a>\n  first: a\n  second: a\nend\n\n\
function open<a>(take c: Cell<a>) returns a\n  let Cell(val: v) = take c\n  return v\nend\n\n\
function pairSum(n: Int) returns Int\n  let d = Duo(first: n, second: n + 5)\n  let Duo(first: x, second: y) = take d\n  return x + y\nend\n\n\
function cellRoundTrip(n: Int) returns Int\n  let c = Cell(val: n)\n  return open(take c)\nend\n\n\
test \"destructure in a test\"\n  assertEq(pairSum(3), 11)\n  assertEq(cellRoundTrip(4), 4)\nend\n";

#[test]
fn p1_03_generic_record_destructure_survives_double_mono() {
    let text = p1_test_passes("gdestr", GENERIC_DESTRUCTURE);
    assert!(text.contains("PASS test  destructure in a test"), "{text}");
    let (_dir, file) = p1_write("gdestr_run", GENERIC_DESTRUCTURE);
    assert_eq!(p1_run(&file, "pairSum", &["3"]), "11");
    assert_eq!(p1_run(&file, "cellRoundTrip", &["3"]), "3");
    let (ok, lean) = p1_sal(&["emit", "lean"], &file);
    assert!(ok && lean.contains("pairSum"), "sal emit lean:\n{lean}");
}

const CONTAINER_ONLY: &str = "record Order\n  id: Int64\n  qty: Int64\nend\n\nrecord Replica\n  id: Int\nend\n\n\
record Line\n  sku: Int\nend\n\nrecord Book\n  lines: List<Line>\nend\n\nchoice Tag\n  Plain\n  Marked(level: Int)\nend\n\n\
function count(q: Queue<Order>) returns Int\n  return queueLength(q)\nend\n\n\
function f() returns Int effects [alloc]\n  let mut q: Queue<Order> = queueNew()\n  let n = count(q)\n  let _ = queueDrop(q)\n  return n\nend\n\n\
function demo(k: Int) returns Int effects [alloc]\n  let m: Map<UInt64, Replica> = mapNew()\n  let n = mapLength(m)\n  mapDrop(m)\n  return n + k\nend\n\n\
function bookLines(b: Book) returns Int\n  return listLength(b.lines)\nend\n\n\
function tags(k: Int) returns Int effects [alloc]\n  let s: Set<Int> = setNew()\n  let xs: List<Tag> = listNew()\n  let n = listLength(xs) + setLength(s)\n  listDrop(xs)\n  setDrop(s)\n  return n + k\nend\n\n\
test \"container-only records\" effects [alloc]\n  assertEq(f(), 0)\n  assertEq(demo(4), 4)\n  assertEq(tags(2), 2)\nend\n";

#[test]
fn p1_04_records_reachable_only_through_container_args_survive_tree_shaking() {
    p1_test_passes("contonly", CONTAINER_ONLY);
    let (_dir, file) = p1_write("contonly_run", CONTAINER_ONLY);
    assert_eq!(p1_run(&file, "f", &[]), "0");
    assert_eq!(p1_run(&file, "demo", &["4"]), "4");
    assert_eq!(p1_run(&file, "tags", &["2"]), "2");
    for entry in ["count", "demo", "bookLines", "tags"] {
        let (ok, text) = p1_sal(&["emit", "llvm", "--entry", entry], &file);
        assert!(ok && !text.contains("unknown record") && !text.contains("unknown choice"), "--entry {entry}:\n{text}");
    }
}

const EDIT_CLOSURES: &str = "function varBound(n: Int) returns Int\n  let mut x = 1\n  let mut g = function() returns Unit do\n    x = x + 10\n  end\n  g()\n  g()\n  return x + n\nend\n\n\
function shadowAtCall(n: Int) returns Int\n  let mut x = 1\n  let g = function() returns Unit do\n    x = x + 10\n  end\n  let mut seen = 0\n  if n > 0\n    let x = 5\n    g()\n    g()\n    seen = x\n  end\n  return x * 1000 + seen\nend\n\n\
function shadowInLoop(n: Int) returns Int\n  let mut x = 0\n  let g = function() returns Unit do\n    x = x + 1\n  end\n  for x in 0..n\n    g()\n  end\n  return x\nend\n\n\
function innocent(n: Int) returns Int\n  return n + 1\nend\n";

#[test]
fn p1_18_edit_closures_bound_by_var_or_called_under_shadowing_stay_static() {
    let (_dir, file) = p1_write("editclos", EDIT_CLOSURES);
    assert_eq!(p1_run(&file, "varBound", &["1"]), "22");
    assert_eq!(p1_run(&file, "shadowAtCall", &["2"]), "21005", "g edits the outer `x`; the shadowing `x` stays 5");
    assert_eq!(p1_run(&file, "shadowAtCall", &["0"]), "1000");
    assert_eq!(p1_run(&file, "shadowInLoop", &["4"]), "4", "the loop variable `x` must not be the captured one");
    assert_eq!(p1_run(&file, "innocent", &["1"]), "2");
}

const SHADOWED_CAPTURES: &str = "function readUnderParam(n: Int) returns Int\n  let x = 1\n  let get = function() returns Int do\n    return x\n  end\n  let h = function(x: Int) returns Int do\n    return get() + x\n  end\n  return h(n)\nend\n\n\
function readUnderArm(n: Int) returns Int\n  let x = 1\n  let get = function() returns Int do\n    return x\n  end\n  let o: Option<Int> = Some(n)\n  let m = match o\n    case Some(x)\n      get() + x\n    case None\n      0\n  end\n  return m\nend\n\n\
function readUnderLet(n: Int) returns Int\n  let x = 1\n  let get = function() returns Int do\n    return x\n  end\n  let x = n\n  return get() * 100 + x\nend\n\n\
function editUnderArm(n: Int) returns Int\n  let mut x = 1\n  let g = function() returns Unit do\n    x = x + 10\n  end\n  let o: Option<Int> = Some(n)\n  let m = match o\n    case Some(x)\n      x\n    case None\n      0\n  end\n  g()\n  let r = match o\n    case Some(x)\n      g()\n      x\n    case None\n      0\n  end\n  return x * 100 + r + m\nend\n";

#[test]
fn p1_18_static_calls_under_a_shadowing_binding_pass_the_captured_local() {
    let (_dir, file) = p1_write("shadowcap", SHADOWED_CAPTURES);
    assert_eq!(p1_run(&file, "readUnderParam", &["5"]), "6", "closure parameter `x` shadows the capture");
    assert_eq!(p1_run(&file, "readUnderArm", &["3"]), "4", "match binding `x` shadows the capture");
    assert_eq!(p1_run(&file, "readUnderLet", &["7"]), "107", "a later `let x` shadows the capture");
    assert_eq!(p1_run(&file, "editUnderArm", &["3"]), "2106", "`g` edits the outer `x` under `case Some(x)`");
}
