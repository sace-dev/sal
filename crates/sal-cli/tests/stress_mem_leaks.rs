//! Stress Wave 2C memory-leak regressions on the JIT (in process), Cranelift AOT and LLVM -O3
//! (`sal build --target native [--release]` linked with a C driver): `String` literals are
//! interned and dynamic strings released (P1-08), `poolDrop` / `bytesDrop` builtins (P1-09),
//! scope-exit release of `Bytes` (P1-10), unnamed fresh containers written into containers
//! (P1-11), closures read from a `List` (P1-12) and live locals on scope exit, early `return`,
//! `break` and `try` unwinding (P1-13), next to explicit `listDrop` / `defer listDrop` (no double
//! free) and explicit double drops (still a trap). `listSet` out of bounds answers `false` on
//! single-word and multi-word lists alike (P2-17). A dynamic `Secret<String>` is released (and so
//! zeroed) when its last local dies, not kept until reclamation (V2 App 3 P1-B6). Every case pins
//! its result, the live runtime allocations after the call, and an upper bound on live `String`s.

use sal_codegen::jit::compile_module_native;
use sal_codegen::runtime::{reset_runtime_state, sal_rt_live_allocations, sal_rt_live_strings};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, PoisonError};

static RT_LOCK: Mutex<()> = Mutex::new(());

const TYPES: &str = r"
record Pt
  x: Int
  y: Int32
end

record Holder
  xs: List<Int>
end
";

/// P1-08: literals are interned; concatenations / slices die with their scope or overwrite.
const STRINGS: &str = r#"
function litLoop(n: Int) returns Int
  var total = 0
  for i in 0..n
    let s = "hello"
    total = total + stringLength(s)
  end
  return total
end

function strLoop(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let s = stringConcat("hello", "world")
    let t = stringSlice(s, 0, 5)
    total = total + stringLength(t) + stringLength(stringConcat(t, "!"))
  end
  return total
end

function accLoop(n: Int) returns Int effects [alloc]
  var acc = ""
  for i in 0..n
    acc = stringConcat(acc, "x")
    if stringLength(acc) > 8
      acc = stringSlice(acc, 0, 2)
    end
  end
  return stringLength(acc)
end
"#;

/// P1-09 / P1-10: `poolDrop`, `bytesDrop` and scope-exit `Bytes`.
const POOLS_BYTES: &str = r"
function poolDropInt(n: Int) returns Int effects [alloc]
  let p: Pool<Int> = poolNew()
  let id = poolAlloc(p, n)
  let r = poolGet(p, id)
  poolDrop(p)
  return r
end

function poolDropWide(n: Int) returns Int effects [alloc]
  let p: Pool<Pt> = poolNew()
  let id = poolAlloc(p, Pt(x: n, y: 2))
  let r = poolGet(p, id).x
  poolDrop(p)
  return r
end

function poolDoubleDrop(n: Int) returns Int effects [alloc]
  let p: Pool<Int> = poolNew()
  poolDrop(p)
  poolDrop(p)
  return n
end

function bytesLoop(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let b = bytesNew()
    bytesPush(b, 7)
    bytesPush(b, 9)
    total = total + bytesLength(b)
  end
  return total
end

function bytesDropped(n: Int) returns Int effects [alloc]
  let b = bytesNew()
  bytesPush(b, 1)
  let r = bytesLength(b)
  bytesDrop(b)
  return r + n
end
";

/// P1-11 / P1-12: unnamed fresh containers written into containers; closures read from a list.
const TEMPS: &str = r"
function tempInPush(n: Int) returns Int effects [alloc]
  let outer: List<Holder> = listNew()
  for i in 0..n
    listPush(outer, Holder(xs: listNew()))
  end
  listSet(outer, 0, Holder(xs: listNew()))
  let r = listLength(outer)
  listDrop(outer)
  return r
end

function tempInPool(n: Int) returns Int effects [alloc]
  let p: Pool<Holder> = poolNew()
  let id = poolAlloc(p, Holder(xs: listNew()))
  let r = listLength(poolGet(p, id).xs)
  poolDrop(p)
  return r + n
end

function tempNested(n: Int) returns Int effects [alloc]
  let outer: List<List<Int>> = listNew()
  listPush(outer, listNew())
  listPush(outer, listClone(listGet(outer, 0)))
  let r = listLength(outer)
  listDrop(outer)
  return r + n
end

function closureRead(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 5)
  let fs: List<Fn(Int) returns Int> = listNew()
  listPush(fs, function(k: Int) returns Int do
    return k + listLength(xs)
  end)
  var t = 0
  for i in 0..n
    let f = listGet(fs, 0)
    t = t + f(i)
  end
  listDrop(fs)
  listDrop(xs)
  return t
end
";

/// P1-13: live locals released on scope exit, early `return`, `break` and `try` unwinding.
const SCOPES: &str = r"
function scopeExit(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  let m: Map<Int, Int> = mapNew()
  let s: Set<Int> = setNew()
  let q: Queue<Int> = queueNew()
  let p: Pool<Int> = poolNew()
  let b = bytesNew()
  listPush(xs, n)
  mapSet(m, 1, n)
  setInsert(s, n)
  queuePush(q, n)
  let id = poolAlloc(p, n)
  bytesPush(b, 1)
  return listLength(xs) + mapLength(m) + setLength(s) + queueLength(q) + poolLength(p) + bytesLength(b)
end

function earlyReturn(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, n)
  if n > 5
    let ys: List<Int> = listNew()
    listPush(ys, 1)
    return listLength(xs) + listLength(ys)
  end
  for i in 0..n
    let zs: List<Int> = listNew()
    listPush(zs, i)
    if i == 2
      break
    end
  end
  return listLength(xs)
end

function mayFail(n: Int) returns Result<Int, Int>
  if n < 0
    return Err(n)
  end
  return Ok(n)
end

function tryUnwind(n: Int) returns Result<Int, Int> effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let v = try mayFail(n)
  return Ok(v + listLength(xs))
end

function runTry(n: Int) returns Int effects [alloc]
  return match tryUnwind(n)
    case Ok(v)
      v
    case Err(e)
      e - 100
  end
end
";

/// P1-13 next to explicit drops, returned containers and aliases; P2-17 `listSet` parity.
const EXPLICIT: &str = r"
function explicitAndDefer(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  defer let _ = listDrop(xs)
  let ys: List<Int> = listNew()
  listPush(ys, n)
  let r = listLength(ys)
  listDrop(ys)
  return r
end

function makeList(n: Int) returns List<Int> effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, n)
  let tmp: List<Int> = listNew()
  listPush(tmp, 1)
  return xs
end

function usesReturned(n: Int) returns Int effects [alloc]
  let xs = makeList(n)
  let ys = xs
  return listGet(xs, 0) + listLength(ys)
end

function aliasKeep(n: Int) returns Int effects [alloc]
  let outer: List<List<Int>> = listNew()
  let inner: List<Int> = listNew()
  listPush(inner, n)
  if n > 0
    let alias = inner
    listPush(alias, 2)
  end
  listPush(outer, inner)
  let got = listGet(outer, 0)
  return listLength(got) * 10 + listLength(inner)
end

function doubleDrop(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listDrop(xs)
  listDrop(xs)
  return n
end

function oobSetInt(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  var r = 0
  if listSet(xs, n, 9)
    r = 1
  end
  return r * 10 + listLength(xs)
end

function oobSetWide(n: Int) returns Int effects [alloc]
  let xs: List<Pt> = listNew()
  listPush(xs, Pt(x: 1, y: 2))
  var r = 0
  if listSet(xs, n, Pt(x: 3, y: 4))
    r = 1
  end
  return r * 10 + listLength(xs)
end
";

/// V2 App 3 P1-B6: each dynamic `Secret<String>` dies with its scope (its scrub marks it, the
/// release zeroes and frees it), also when a plain alias shares the handle.
const SECRETS: &str = r#"
function secretLoop(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let k = secret(stringConcat("hunter2", "-key"))
    let _ = k
    total = total + 1
  end
  return total
end

function secretAlias(n: Int) returns Int effects [alloc]
  let p = stringConcat("abc", "def")
  let k = secret(p)
  let _ = k
  return stringLength(p) + n
end
"#;

/// `(function, argument, result or None for a trap, max live String buffers after the call)`;
/// every successful call must also leave zero live runtime allocations.
type Case = (&'static str, i64, Option<i64>, i64);

const CASES: &[Case] = &[
    ("litLoop", 20_000, Some(100_000), 1), ("strLoop", 20_000, Some(220_000), 3), ("accLoop", 20_000, Some(8), 6),
    ("poolDropInt", 7, Some(7), 0), ("poolDropWide", 8, Some(8), 0), ("poolDoubleDrop", 0, None, 0),
    ("bytesLoop", 20_000, Some(40_000), 0), ("bytesDropped", 2, Some(3), 0), ("tempInPush", 500, Some(500), 0),
    ("tempInPool", 3, Some(3), 0), ("tempNested", 1, Some(3), 0), ("closureRead", 1_000, Some(500_500), 0),
    ("scopeExit", 4, Some(6), 0), ("earlyReturn", 9, Some(2), 0), ("earlyReturn", 4, Some(1), 0),
    ("runTry", 5, Some(6), 0), ("runTry", -3, Some(-103), 0), ("explicitAndDefer", 4, Some(1), 0),
    ("usesReturned", 6, Some(7), 0), ("aliasKeep", 3, Some(22), 0), ("aliasKeep", 0, Some(11), 0),
    ("doubleDrop", 0, None, 0), ("oobSetInt", 5, Some(1), 0), ("oobSetInt", 0, Some(11), 0),
    ("oobSetWide", 5, Some(1), 0), ("oobSetWide", -1, Some(1), 0), ("oobSetWide", 0, Some(11), 0),
    ("secretLoop", 2_000, Some(2_000), 2), ("secretAlias", 1, Some(7), 2),
];

fn source() -> String {
    [TYPES, STRINGS, POOLS_BYTES, TEMPS, SCOPES, EXPLICIT, SECRETS].concat()
}

#[test]
fn jit_releases_every_leak_class() {
    let module = sal_core::parse_module(&source()).expect("parse");
    sal_core::check_module(&module).expect("check");
    let compiled = compile_module_native(&module).expect("JIT compile");
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    for &(name, arg, want, strings) in CASES {
        reset_runtime_state();
        match (compiled.call_i64(name, &[arg]), want) {
            (Ok(got), Some(w)) => {
                assert_eq!(got, w, "JIT {name}({arg})");
                assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}({arg}) leaked runtime allocations");
                assert!(sal_rt_live_strings() <= strings, "JIT {name}({arg}) keeps {} strings", sal_rt_live_strings());
            }
            (Err(_), None) => {}
            (got, want) => panic!("JIT {name}({arg}): got {got:?}, want {want:?}"),
        }
    }
    reset_runtime_state();
    assert_eq!(compiled.call_i64("litLoop", &[3]).ok(), Some(15));
    assert_eq!(sal_rt_live_strings(), 1, "a literal is interned once on the calling thread");
    reset_runtime_state();
}

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let path = std::env::temp_dir().join(format!("sal_stress_leaks_{tag}_{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// C driver: `argv[1]` picks a case, `argv[2]` is its argument; prints `result live strings flag`.
fn harness() -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         extern int64_t sal_rt_live_allocations(void);\nextern int64_t sal_rt_live_strings(void);\n\
         extern int64_t sal_rt_has_arith_error(void);\n",
    );
    let mut arms = String::new();
    let mut declared: Vec<&str> = Vec::new();
    for (idx, (name, ..)) in CASES.iter().enumerate() {
        if !declared.contains(name) {
            declared.push(name);
            let _ = writeln!(c, "extern int64_t {name}(int64_t);");
        }
        let _ = writeln!(arms, "    case {idx}: r = {name}(n); break;");
    }
    let _ = write!(
        c,
        "int main(int argc, char **argv) {{\n  int64_t r = 0, n = argc > 2 ? atoll(argv[2]) : 0;\n  \
         switch (argc > 1 ? atoi(argv[1]) : -9) {{\n{arms}    default: return 99;\n  }}\n  \
         printf(\"%lld %lld %lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations(), \
         (long long)sal_rt_live_strings(), (long long)sal_rt_has_arith_error());\n  return 0;\n}}\n"
    );
    c
}

/// Build the module (`release`: LLVM -O3) and link it with the driver.
fn build(dir: &Path, release: bool) -> PathBuf {
    let (src, obj) = (dir.join("leaks.sal"), dir.join("leaks.o"));
    fs::write(&src, source()).expect("write source");
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.current_dir(dir).args(["build", "--target", "native"]);
    if release {
        cmd.arg("--release");
    }
    let out = cmd.arg(&src).arg("-o").arg(&obj).output().expect("sal build");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "sal build: {}{text}", String::from_utf8_lossy(&out.stderr));
    let flags = text.split_once("(link flags: ").and_then(|(_, rest)| rest.split_once(')')).map_or("", |(f, _)| f);
    let (main_c, exe) = (dir.join("main.c"), dir.join("leaks"));
    fs::write(&main_c, harness()).expect("write driver");
    let link = Command::new("cc").arg(&main_c).arg(&obj).arg(dir.join("libsal_rt.a")).args(flags.split_whitespace())
        .arg("-lpthread").arg("-o").arg(&exe).output().expect("cc");
    assert!(link.status.success(), "link: {}", String::from_utf8_lossy(&link.stderr));
    exe
}

#[test]
fn aot_and_llvm_o3_release_every_leak_class() {
    if !Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("skipping native execution: no C compiler");
        return;
    }
    for (label, release) in [("aot", false), ("o3", true)] {
        let dir = TempDir::new(label);
        let exe = build(&dir.0, release);
        for (idx, &(name, arg, want, strings)) in CASES.iter().enumerate() {
            let out = Command::new(&exe).arg(idx.to_string()).arg(arg.to_string()).output().expect("run driver");
            let words: Vec<i64> = String::from_utf8_lossy(&out.stdout).split_whitespace().filter_map(|w| w.parse().ok()).collect();
            match want {
                Some(w) => {
                    assert!(out.status.success(), "{label} {name}({arg}) trapped");
                    assert_eq!(words.get(..2), Some(&[w, 0][..]), "{label} {name}({arg}): [result, live]");
                    assert!(words.get(2).is_some_and(|&s| s <= strings), "{label} {name}({arg}) strings: {words:?}");
                    assert_eq!(words.get(3), Some(&0), "{label} {name}({arg}) error flag");
                }
                None => assert!(!out.status.success(), "{label} {name}({arg}) must trap: {words:?}"),
            }
        }
    }
}
