//! Phase 1.1.1 features (for / break / continue, bitwise + checked shifts and rotates,
//! bounds-checked arrays, assertions, branch expressions, namespaces and disjoint field
//! `edit`s) compiled and executed on every available source toolchain.

mod common;

use common::{TempDir, check_sal, emit_checked, find_kotlinc, find_rustc, find_swiftc, find_wgsl_runner, locate_matiec, node_available, run_checked};
use sal_emit::{ALL_EMIT_TARGETS, EmitTarget, emit_module};
use sal_core::parse_module;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// `(name, SAL source, also runs on WGSL, [(k, Some(result) | None = must trap)])`.
type Case = (&'static str, &'static str, bool, &'static [(i32, Option<i64>)]);

const BITS32: &str = "function entry(k: Int32) returns Int32
  let a: Int32 = 12
  let b: Int32 = 10
  var r: Int32 = (a & b) * 100 + (a | b) * 10 + (a ^ b)
  let m: Int32 = -16
  r = r + (m >> 2)
  let u: UInt32 = 0xF000_0000
  let n: UInt32 = 28
  r = r + ((u >> n) as Int32)
  r = r + (rotateRight(1 as UInt32, n) as Int32)
  let s: Int32 = 0x4000_0000
  r = r + ((s << 1) >> 30)
  r = r + ~a
  r = r + (rotateLeft(u, 4 as UInt32) as Int32)
  return r + k
end
";

const BITS_NARROW: &str = "function entry(k: Int32) returns Int
  let x: UInt8 = 0x0F
  let y: Int8 = 0x40
  let z: Int8 = -128
  let w: UInt8 = 0x81
  let h: UInt16 = 1
  if k == 1
    return (w << ((k as UInt8) * 8)) as Int
  end
  var xs = [10, 20, 30]
  var bytes: Array<UInt8, 3> = [1, 2, 3]
  let i: UInt32 = 2
  arraySet(edit bytes, i, 250)
  var total = 0
  for p in 0..arrayLength(xs)
    total = total + arrayGet(xs, p)
  end
  arraySet(edit xs, 0, total)
  let at: UInt32 = k as UInt32
  var r: Int = (~x) as Int
  r = r * 1000 + ((y << 1) as Int)
  r = r + ((z >> 7) as Int)
  r = r + (rotateLeft(w, 1) as Int)
  r = r + (rotateRight(h, 1 as UInt32) as Int)
  r = r + (rotateLeft(z, 1) as Int)
  let big: UInt64 = 18446744073709551615
  r = r + ((big >> 60) as Int)
  let neg: Int = -1
  r = r + (neg << 63 >> 62)
  return r + arrayGet(xs, 0) * 1000000 + (arrayGet(bytes, at) as Int)
end
";

const LOOPS32: &str = "function entry(k: Int32) returns Int32
  var total: Int32 = 0
  let hi: Int32 = 100
  for index in 0..hi
    if index % 2 == 1
      continue
    end
    if index >= 10
      break
    end
    total = total + index
  end
  var n: Int32 = 0
  while true
    n = n + 1
    if n < 5
      continue
    end
    break
  end
  let lo: UInt32 = 4294967290
  let top: UInt32 = 4294967295
  var last: UInt32 = 0
  for i in lo..top
    last = i
  end
  var hits: Int32 = 0
  for j in hi..total
    hits = hits + 1
  end
  let lazy = k != 0 and if 100 / k > 1
    true
  else
    false
  end
  if lazy
    hits = hits + 1000
  end
  return total * 100 + n * 10 + hits + ((top - last) as Int32)
end
";

const LOOP_MATCH: &str = "choice Step
  Skip
  Stop
  Add(n: Int)
end
function pick(i: Int) returns Step
  if i == 2
    return Skip
  end
  if i == 5
    return Stop
  end
  return Add(n: i)
end
function entry(k: Int32) returns Int
  var total = 0
  for i in 0..10
    match pick(i)
      case Skip
        continue
      case Stop
        break
      case Add(n)
        total = total + n
    end
  end
  total = total + if total > 5
    100
  else
    0
  end
  var t2 = 0
  for i in 0..10
    t2 = t2 + if i == 3
      continue
    else if i > 5
      break
    else
      i
    end
  end
  let sign = match pick(k as Int)
    case Skip
      -1
    case Stop
      -2
    case Add(n)
      n
  end
  return total * 100 + t2 + sign * 100000
end
";

const ARRAYS32: &str = "function bump(edit xs: Array<Int32, 2>, i: Int32) returns Unit
  let next = arrayGet(xs, i) + 1
  arraySet(edit xs, i, next)
  return Unit
end
function entry(k: Int32) returns Int32
  var xs: Array<Int32, 3> = [10, 20, 30]
  arraySet(edit xs, 1, 25)
  var total: Int32 = 0
  let n: Int32 = 3
  for i in 0..n
    total = total + arrayGet(xs, i)
  end
  let ys: Array<Int32, 2> = [5, 7]
  var zs = ys
  bump(edit zs, 1)
  let j: UInt32 = 2
  arraySet(edit xs, j, 1)
  let idx: Int32 = k
  return total * 1000 + arrayGet(ys, 1) * 100 + arrayGet(zs, 1) * 10 + arrayGet(xs, idx)
end
";

const BANK32: &str = "record Account
  balance: Int32
end
record Bank
  low: Account
  high: Account
end
function swap(edit a: Account, edit b: Account) returns Unit
  let t = a
  a = b
  b = t
  return Unit
end
function move(edit from: Account, edit to: Account, amount: Int32) returns Unit
  from.balance = from.balance - amount
  to.balance = to.balance + amount
  return Unit
end
function entry(k: Int32) returns Int32
  var vault = Bank(low: Account(balance: 100), high: Account(balance: 7))
  move(edit vault.low, edit vault.high, 30 + k)
  swap(edit vault.low, edit vault.high)
  return vault.low.balance * 1000 + vault.high.balance
end
";

const NAMESPACES: &str = "namespace shapes
  choice Shape
    Square(side: Int)
    Rect(w: Int, h: Int)
  end
  private function square(n: Int) returns Int
    return n * n
  end
  function area(s: Shape) returns Int
    return match s
      case Square(side)
        square(side)
      case Rect(w, h)
        w * h
    end
  end
  test \"square area\"
    assertEq(area(Square(side: 4)), 16)
  end
end
namespace other
  function area() returns Int
    return 1
  end
end
function entry(k: Int32) returns Int
  return shapes::area(shapes::Rect(w: 2, h: 5)) + other::area() + shapes::area(shapes::Square(side: 3)) + (k as Int)
end
";

const CHECKS32: &str = "function entry(k: Int32) returns Int32
  let one: Int32 = 1
  let u: UInt32 = 1
  let c: UInt32 = 32
  assertEq(2 + 2, 4)
  assert(k < 5)
  assertEq(u + 6, 7)
  if k == 1
    assertEq(k + 1, 3)
  end
  if k == 2
    return one << (k * 16)
  end
  if k == 3
    return one >> (k - 4)
  end
  if k == 4
    return rotateLeft(u, c) as Int32
  end
  return one << (k + 31)
end
";

const CASES: &[Case] = &[
    ("bits32", BITS32, true, &[(0, Some(973))]),
    ("bits_narrow", BITS_NARROW, false, &[(0, Some(60_272_657)), (2, Some(60_272_906)), (1, None), (3, None)]),
    ("loops32", LOOPS32, true, &[(0, Some(2051))]),
    ("loop_match", LOOP_MATCH, false, &[(0, Some(10_812)), (2, Some(-89_188))]),
    ("arrays32", ARRAYS32, true, &[(0, Some(65_790)), (2, Some(65_781)), (3, None), (-1, None)]),
    ("bank32", BANK32, true, &[(0, Some(37_070))]),
    ("namespaces", NAMESPACES, false, &[(0, Some(20))]),
    ("checks32", CHECKS32, true, &[(0, Some(-2_147_483_648)), (7, None), (1, None), (2, None), (3, None), (4, None)]),
];

/// Compares one run: `Some(stdout)` for a clean exit, `None` for a trap.
fn verdict(target: &str, name: &str, k: i32, want: Option<i64>, got: Option<&str>) {
    let got = got.map(str::trim).map(|o| o.strip_prefix("RESULT=").and_then(|r| r.split_whitespace().next()).unwrap_or(o));
    match (want, got) {
        (Some(v), Some(out)) => assert_eq!(out, v.to_string(), "{target} `{name}` k={k}"),
        (None, None) => {}
        (want, got) => panic!("{target} `{name}` k={k}: expected {want:?} (None = trap), got {got:?}"),
    }
}

/// Builds each case once (`build(name, src, dir) -> artifact`), then runs every `k`.
fn native(target: &str, keep: fn(&Case) -> bool, build: impl Fn(&str, &str, &Path) -> PathBuf, run: impl Fn(&Path, i32) -> Command) {
    for (name, src, _, runs) in CASES.iter().filter(|c| keep(c)) {
        let dir = TempDir::new(&format!("p111_{target}_{name}"));
        let bin = build(name, src, dir.path());
        for &(k, want) in *runs {
            let out = run(&bin, k).output().unwrap_or_else(|e| panic!("run {target} `{name}`: {e}"));
            let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
            verdict(target, name, k, want, out.status.success().then_some(stdout.as_str()));
        }
    }
}

fn run_with(program: &Path, pre: Option<&Path>, k: i32) -> Command {
    let mut cmd = Command::new(program);
    cmd.args(pre).arg(k.to_string());
    cmd
}

/// Writes `emitted + driver` to `dir/file` and compiles it with `compiler args.. file -o prog`.
fn compiled(dir: &Path, file: &str, source: String, compiler: &Path, args: &[&str]) -> PathBuf {
    let (src_path, bin) = (dir.join(file), dir.join("prog"));
    fs::write(&src_path, &source).expect("write source");
    run_checked(Command::new(compiler).args(args).arg(&src_path).arg("-o").arg(&bin), &format!("{} {file}:\n{source}", compiler.display()));
    bin
}

#[test]
fn p111_c11_executes() {
    let main = "#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {\n  if (argc < 2) return 2;\n  printf(\"%lld\\n\", (long long)entry((int32_t)atoi(argv[1])));\n  return 0;\n}\n";
    let cc_args = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"];
    native("c11", |_| true, |_name, src, dir| compiled(dir, "prog.c", format!("{}\n{main}", emit_checked(src, EmitTarget::C)), Path::new("cc"), &cc_args), |b, k| run_with(b, None, k));
}

#[test]
fn p111_rust_executes() {
    let rustc = find_rustc();
    let main = "fn main() {\n    let k: i32 = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(0);\n    println!(\"{}\", entry(k));\n}\n";
    native("rust", |_| true, |_name, src, dir| compiled(dir, "prog.rs", format!("{}\n{main}", emit_checked(src, EmitTarget::Rust)), &rustc, &["-O", "-D", "warnings"]), |b, k| run_with(b, None, k));
}

#[test]
fn p111_swift_executes() {
    let Some(swiftc) = find_swiftc() else { return };
    let main = "let k = Int32(CommandLine.arguments[1]) ?? 0\nprint(entry(k))\n";
    native("swift", |_| true, |_name, src, dir| compiled(dir, "main.swift", format!("{}\n{main}", emit_checked(src, EmitTarget::Swift)), &swiftc, &["-Onone"]), |b, k| run_with(b, None, k));
}

#[test]
fn p111_js_executes() {
    if !node_available() { return }
    native("js", |_| true, |_name, src, dir| {
        fs::write(dir.join("mod.mjs"), emit_checked(src, EmitTarget::Js)).expect("write JS");
        fs::write(dir.join("run.mjs"), "import { entry } from './mod.mjs';\nconsole.log(String(entry(BigInt(process.argv[2]))));\n").expect("write JS driver");
        dir.join("run.mjs")
    }, |script, k| run_with(Path::new("node"), Some(script), k));
}

/// Kotlin compiles slowly, so every case lands in one jar under its own package.
#[test]
fn p111_kotlin_executes() {
    let Some(kotlinc) = find_kotlinc() else { return };
    let dir = TempDir::new("p111_kotlin");
    let (mut main, mut sources) = (String::from("fun main() {\n"), Vec::new());
    for (idx, (name, src, _, runs)) in CASES.iter().enumerate() {
        let code = emit_checked(src, EmitTarget::Kotlin);
        let split = code.lines().take_while(|l| l.starts_with("@file:")).map(|l| l.len() + 1).sum::<usize>();
        sources.push(dir.path().join(format!("{name}.kt")));
        fs::write(&sources[idx], format!("{}package p{idx}\n{}", &code[..split], &code[split..])).expect("write Kotlin");
        for (k, _) in *runs {
            let _ = writeln!(main, "    println(\"{idx} {k} \" + try {{ p{idx}.entry({k}).toString() }} catch (e: Throwable) {{ \"TRAP\" }})");
        }
    }
    fs::write(dir.path().join("Main.kt"), main + "}\n").expect("write Kotlin main");
    let jar = dir.path().join("p111.jar");
    run_checked(Command::new(&kotlinc).args(&sources).arg(dir.path().join("Main.kt")).args(["-include-runtime", "-nowarn", "-d"]).arg(&jar), "kotlinc");
    let out = run_checked(Command::new("java").arg("-jar").arg(&jar), "java -jar");
    let mut lines = out.lines();
    for (idx, (name, _, _, runs)) in CASES.iter().enumerate() {
        for &(k, want) in *runs {
            let line = lines.next().unwrap_or_default();
            let got = line.strip_prefix(&format!("{idx} {k} ")).unwrap_or_else(|| panic!("kotlin line `{line}`"));
            verdict("kotlin", name, k, want, (got != "TRAP").then_some(got));
        }
    }
}

#[test]
fn p111_wgsl_executes() {
    let Some(runner) = find_wgsl_runner() else { return };
    native("wgsl", |c| c.2, |_name, src, dir| {
        fs::write(dir.join("shader.wgsl"), emit_checked(src, EmitTarget::Wgsl)).expect("write WGSL");
        dir.join("shader.wgsl")
    }, |shader, k| {
        let (base, path) = (fs::read_to_string(shader).expect("read WGSL"), shader.with_file_name(format!("case_{}.wgsl", k.unsigned_abs())));
        fs::write(&path, format!("{base}\nfn p111_case() -> i32 {{\n    return entry({k});\n}}\n")).expect("write WGSL case");
        let mut cmd = Command::new(&runner);
        cmd.arg(&path).args(["--entry", "p111_case"]);
        cmd
    });
}

/// MatIEC `iec2c` lowers the ST to C for a driver calling `ENTRY(EN, &ENO, k, &fault, &code)`.
/// ST has no payload choices, so `loop_match` / `namespaces` must be rejected, not miscompiled.
#[test]
fn p111_st_executes() {
    let Some(matiec) = locate_matiec() else { return };
    if matiec.c_inc.is_none() { return; }
    CASES.iter().filter(|c| matches!(c.0, "loop_match" | "namespaces")).for_each(|c| assert!(emit_module(&check_sal(c.1), EmitTarget::St).is_err_and(|e| e.to_string().contains("payload")), "{}", c.0));
    native("st", |c| !matches!(c.0, "loop_match" | "namespaces"), |name, src, dir| {
        matiec.compile_entry_i32_into(dir, name, &emit_checked(src, EmitTarget::St), false).expect("matiec c_inc checked")
    }, |b, k| run_with(b, None, k));
}

/// Segment-prefix aliasing: disjoint fields may both be `edit`ed; overlapping paths may not.
#[test]
fn p111_call_aliasing_is_segment_prefix_disjointness() {
    let prelude = "record Account\n  balance: Int32\nend\nrecord Bank\n  low: Account\n  high: Account\nend\n\
        function peek(edit a: Account, b: Bank) returns Unit\n  a.balance = b.high.balance\n  return Unit\nend\n\
        function eat(take b: Bank, a: Account) returns Int32\n  return b.low.balance + a.balance\nend\n";
    let targets = ALL_EMIT_TARGETS;
    for call in ["peek(edit bank.low, bank)\n  return 0", "return eat(take bank, bank.high)"] {
        let src = format!("{prelude}function entry(k: Int32) returns Int32\n  var bank = Bank(low: Account(balance: k), high: Account(balance: 2))\n  {call}\nend\n");
        let module = parse_module(&src).unwrap_or_else(|e| panic!("parse: {e}"));
        for target in targets {
            let err = emit_module(&module, target).err().unwrap_or_else(|| panic!("{target:?} accepted aliased `{call}`"));
            assert!(err.to_string().contains("aliased"), "{target:?}: {err}");
        }
    }
    targets.into_iter().for_each(|target| drop(emit_checked(BANK32, target)));
}
