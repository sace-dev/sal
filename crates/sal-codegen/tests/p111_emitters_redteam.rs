//! Red-team regressions for the Phase 1.1.1 Wave 2B source emitters. Every case runs on each
//! target that supports it (`None` = must trap): Kotlin value semantics and structural `==`,
//! `expected`-typed rotates, untyped branch operands, never-valued branches, ST index widths,
//! NaN equality, C11 records with `Array` fields, hygienic Rust temporaries, `arrayLength`
//! effects, branchy contracts and C header / AOT namespace symbols.

mod common;

use common::{TempDir, check_sal, compile_and_link_aot, node_available};
use sal_codegen::emit::{CEmitOptions, emit_c_with_options};
use sal_codegen::{EmitTarget, emit_module};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const C: u8 = 1;
const RS: u8 = 2;
const JS: u8 = 4;
const SW: u8 = 8;
const KT: u8 = 16;
const ST: u8 = 32;
const WG: u8 = 64;
const ALL: u8 = 127;

/// `(name, SAL source, target mask, [(k, Some(result) | None = must trap)])`.
type Case = (&'static str, String, u8, &'static [(i32, Option<i64>)]);

const KT_DEEP: &str = "record Cell
  v: Array<Int32, 2>
end
choice Slot
  Empty
  Held(xs: Array<Int32, 2>)
end
function entry(k: Int32) returns Int32
  var grid: Array<Array<Int32, 2>, 2> = [[1, 2], [3, 4]]
  var row = arrayGet(grid, 0)
  arraySet(edit row, 0, 99)
  let cells: Array<Cell, 2> = [Cell(v: [1, 2]), Cell(v: [3, 4])]
  var c = arrayGet(cells, 1)
  c.v = [7, 8]
  var held: Array<Int32, 2> = [5, 6]
  let s = Held(xs: held)
  arraySet(edit held, 0, 50)
  var r: Int32 = arrayGet(arrayGet(grid, 0), 0) * 1000 + arrayGet(arrayGet(cells, 1).v, 0) * 100
  match s
    case Held(xs)
      r = r + arrayGet(xs, 0) * 10
    case Empty
      r = r + 0
  end
  let a = Cell(v: [5, 6])
  let b = Cell(v: [5, 6])
  if a == b
    r = r + 1
  end
  if arrayGet(grid, 1) == [3, 4]
    r = r + 2000
  end
  let wide: Array<Int32, 3> = [1, 2, 3]
  assertEq(wide, [1, 2, 3])
  assertEq(a, b)
  if k == 1
    assertEq(a, Cell(v: [5, 7]))
  end
  return r
end
";

const ROTATE: &str = "function entry(k: Int32) returns Int32
  let x: UInt8 = rotateRight(1, 1)
  let w: UInt8 = rotateLeft(1, 7)
  let y: UInt32 = rotateRight(1, 1)
  var r: Int32 = 0
  if x == 128 and w == x
    r = r + 1
  end
  if y == 2147483648
    r = r + 10
  end
  return r + k
end
";

const ROTATE32: &str = "function entry(k: Int32) returns Int32
  let y: UInt32 = rotateRight(1, 1)
  var r: Int32 = 0
  if y == 2147483648
    r = r + 10
  end
  return r + k
end
";

const BRANCH32: &str = "function entry(k: Int32) returns Int32
  let n: Int32 = 5
  let s: Int32 = 3 + if k > 0
    1
  else
    2
  end
  let t: Int32 = (if k > 0
    1
  else
    2
  end) * 2 + n
  return s * 100 + t
end
";

const NEVER: &str = "function pick(k: Int32) returns Int32
  let x: Int32 = if k > 0
    return 7
  else
    return 9
  end
  return x
end
function entry(k: Int32) returns Int32
  return pick(k) * 10 + pick(0 - k)
end
";

const NAN: &str = "function entry(k: Int32) returns Int32
  let z: Float = 0.0
  let a: Array<Float, 1> = [z / z]
  var r: Int32 = 0
  if a == a
    r = r + 1
  end
  let f: Array<Float32, 1> = [0.5]
  assertEq([0.5], f)
  if [0.25] == f
    r = r + 10
  end
  if k == 1
    assertEq(a, a)
  end
  return r + 100
end
";

const CBOX: &str = "record Box
  tag: Int32
  data: Array<Int32, 3>
end
choice Shape
  Blank
  Full(cells: Array<Int32, 2>, n: Int32)
end
function keep(take b: Box) returns Box
  return b
end
function entry(k: Int32) returns Int32
  let a: Array<Int32, 3> = [1, 2, 3]
  let b = Box(tag: 7, data: a)
  let c = keep(take b)
  let z: Box = if k > 0
    Box(tag: 1, data: [9, 9, 9])
  else
    c
  end
  let s = Full(cells: [4, 5], n: 6)
  var r: Int32 = arrayGet(c.data, 2) * 1000 + c.tag * 100 + z.tag
  match s
    case Full(cells, n)
      r = r + arrayGet(cells, 1) * 10000 + n * 10
    case Blank
      r = r + 0
  end
  return r
end
";

const HYGIENE: &str = "function entry(k: Int32) returns Int32
  var xs: Array<Int32, 3> = [1, 2, 3]
  let sal_ai: Int32 = 2
  let sal_av: Int32 = 40
  arraySet(edit xs, 0, sal_ai + sal_av)
  arraySet(edit xs, sal_ai, sal_av + k)
  return arrayGet(xs, 0) * 100 + arrayGet(xs, 2)
end
";

const ALEN: &str = "function boom(k: Int32) returns Int32
  return 10 / k
end
function entry(k: Int32) returns Int32
  var r: Int32 = 0
  if arrayLength([boom(k), 2]) == 2
    r = 5
  end
  return r
end
";

const CONTRACT: &str = "function clampUp(x: Int32) returns Int32
  requires if x > 100
    false
  else
    true
  end
  ensures if x > 0
    result > old(x)
  else
    result == 1
  end
do
  if x > 0
    return x + 1
  end
  return 1
end
function entry(k: Int32) returns Int32
  return clampUp(k)
end
";

/// Long arrays indexed by every index type the checker admits (`Int32`, `UInt32`, `Int`): the
/// ST bounds helper compares in `LINT`, so its length parameter never overflows the index type.
fn wide_index_src() -> String {
    let zeros = |n: usize| vec!["0"; n].join(", ");
    format!(
        "function entry(k: Int32) returns Int32\n  var xs: Array<Int32, 200> = [{}]\n  var i: Int32 = 120\n  if k == 1\n    i = -1\n  end\n  arraySet(edit xs, i, 7)\n  var ys: Array<Int32, 300> = [{}]\n  let u: UInt32 = 250\n  let w: Int = 150\n  arraySet(edit ys, u, 9)\n  arraySet(edit ys, w, 3)\n  return arrayGet(xs, i) * 10 + arrayGet(ys, u) + arrayGet(ys, w) * 100\nend\n",
        zeros(200),
        zeros(300)
    )
}

fn cases() -> Vec<Case> {
    vec![
        ("kt_deep", KT_DEEP.into(), RS | JS | SW | KT, &[(0, Some(3351)), (1, None)]),
        ("rotate", ROTATE.into(), ALL & !WG, &[(0, Some(11)), (2, Some(13))]),
        ("rotate32", ROTATE32.into(), ALL, &[(0, Some(10))]),
        ("branch32", BRANCH32.into(), ALL, &[(0, Some(509)), (1, Some(407))]),
        ("never", NEVER.into(), ALL, &[(0, Some(99)), (1, Some(79))]),
        ("nan", NAN.into(), RS | JS | KT, &[(0, Some(100)), (1, None)]),
        ("cbox", CBOX.into(), C | RS | JS | SW | KT, &[(0, Some(53_767)), (1, Some(53_761))]),
        ("hygiene", HYGIENE.into(), ALL, &[(0, Some(4240)), (1, Some(4241))]),
        ("alen", ALEN.into(), ALL, &[(1, Some(5)), (0, None)]),
        ("contract", CONTRACT.into(), ALL, &[(0, Some(1)), (5, Some(6)), (200, None)]),
        ("wide_index", wide_index_src(), ALL & !WG, &[(0, Some(379)), (1, None)]),
    ]
}

fn emit(src: &str, target: EmitTarget, name: &str) -> String {
    emit_module(&check_sal(src), target).unwrap_or_else(|e| panic!("emit {target:?} `{name}`: {e}"))
}

fn tool(cands: &[&str], probes: &[&str]) -> Option<PathBuf> {
    let ok = |c: &PathBuf, p: &str| Command::new(c).arg(p).output().is_ok_and(|o| o.status.success());
    cands.iter().map(|c| PathBuf::from(c.replace('~', &std::env::var("HOME").unwrap_or_default()))).find(|c| probes.iter().any(|p| ok(c, p)))
}

fn checked(cmd: &mut Command, what: &str) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("spawn {what}: {e}"));
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    assert!(out.status.success(), "{what} failed:\n{}\n{}", text(&out.stdout), text(&out.stderr));
    text(&out.stdout)
}

fn verdict(target: &str, name: &str, k: i32, want: Option<i64>, got: Option<&str>) {
    let got = got.map(str::trim).map(|o| o.strip_prefix("RESULT=").and_then(|r| r.split_whitespace().next()).unwrap_or(o));
    match (want, got) {
        (Some(v), Some(out)) => assert_eq!(out, v.to_string(), "{target} `{name}` k={k}"),
        (None, None) => {}
        (want, got) => panic!("{target} `{name}` k={k}: expected {want:?} (None = trap), got {got:?}"),
    }
}

/// Builds each case for `mask` once (`build(name, src, dir) -> artifact`), then runs every `k`.
fn native(target: &str, mask: u8, build: impl Fn(&str, &str, &Path) -> PathBuf, run: impl Fn(&Path, i32) -> Command) {
    for (name, src, _, runs) in cases().into_iter().filter(|c| c.2 & mask != 0) {
        let dir = TempDir::new(&format!("p111rt_{target}_{name}"));
        let bin = build(name, &src, dir.path());
        for &(k, want) in runs {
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

fn compiled(dir: &Path, file: &str, source: String, compiler: &Path, args: &[&str]) -> PathBuf {
    let (src_path, bin) = (dir.join(file), dir.join("prog"));
    fs::write(&src_path, &source).expect("write source");
    checked(Command::new(compiler).args(args).arg(&src_path).arg("-o").arg(&bin), &format!("{} {file}:\n{source}", compiler.display()));
    bin
}

#[test]
fn redteam_c11_executes_under_werror() {
    let main = "#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {\n  if (argc < 2) return 2;\n  printf(\"%lld\\n\", (long long)entry((int32_t)atoi(argv[1])));\n  return 0;\n}\n";
    let args = ["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"];
    native("c11", C, |name, src, dir| compiled(dir, "prog.c", format!("{}\n{main}", emit(src, EmitTarget::C, name)), Path::new("cc"), &args), |b, k| run_with(b, None, k));
}

#[test]
fn redteam_rust_executes() {
    let rustc = PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()));
    let main = "fn main() {\n    let k: i32 = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(0);\n    println!(\"{}\", entry(k));\n}\n";
    native("rust", RS, |name, src, dir| compiled(dir, "prog.rs", format!("{}\n{main}", emit(src, EmitTarget::Rust, name)), &rustc, &["-O", "-D", "warnings"]), |b, k| run_with(b, None, k));
}

#[test]
fn redteam_js_executes() {
    if !node_available() { return }
    native("js", JS, |name, src, dir| {
        fs::write(dir.join("mod.mjs"), emit(src, EmitTarget::Js, name)).expect("write JS");
        fs::write(dir.join("run.mjs"), "import { entry } from './mod.mjs';\nconsole.log(String(entry(BigInt(process.argv[2]))));\n").expect("write JS driver");
        dir.join("run.mjs")
    }, |script, k| run_with(Path::new("node"), Some(script), k));
}

#[test]
fn redteam_swift_executes() {
    let Some(swiftc) = tool(&["swiftc", "~/.local/bin/swiftc"], &["--version"]) else { return };
    let main = "let k = Int32(CommandLine.arguments[1]) ?? 0\nprint(entry(k))\n";
    native("swift", SW, |name, src, dir| compiled(dir, "main.swift", format!("{}\n{main}", emit(src, EmitTarget::Swift, name)), &swiftc, &["-Onone"]), |b, k| run_with(b, None, k));
}

/// Kotlin compiles slowly, so every case lands in one jar under its own package.
#[test]
fn redteam_kotlin_executes() {
    let Some(kotlinc) = tool(&["kotlinc", "~/.local/bin/kotlinc"], &["-version"]) else { return };
    let dir = TempDir::new("p111rt_kotlin");
    let kt_cases: Vec<Case> = cases().into_iter().filter(|c| c.2 & KT != 0).collect();
    let (mut main, mut sources) = (String::from("fun main() {\n"), Vec::new());
    for (idx, (name, src, _, runs)) in kt_cases.iter().enumerate() {
        let code = emit(src, EmitTarget::Kotlin, name);
        let split = code.lines().take_while(|l| l.starts_with("@file:")).map(|l| l.len() + 1).sum::<usize>();
        sources.push(dir.path().join(format!("{name}.kt")));
        fs::write(&sources[idx], format!("{}package p{idx}\n{}", &code[..split], &code[split..])).expect("write Kotlin");
        for (k, _) in *runs {
            let _ = writeln!(main, "    println(\"{idx} {k} \" + try {{ p{idx}.entry({k}).toString() }} catch (e: Throwable) {{ \"TRAP\" }})");
        }
    }
    fs::write(dir.path().join("Main.kt"), main + "}\n").expect("write Kotlin main");
    let jar = dir.path().join("p111rt.jar");
    checked(Command::new(&kotlinc).args(&sources).arg(dir.path().join("Main.kt")).args(["-include-runtime", "-nowarn", "-d"]).arg(&jar), "kotlinc");
    let out = checked(Command::new("java").arg("-jar").arg(&jar), "java -jar");
    let mut lines = out.lines();
    for (idx, (name, _, _, runs)) in kt_cases.iter().enumerate() {
        for &(k, want) in *runs {
            let line = lines.next().unwrap_or_default();
            let got = line.strip_prefix(&format!("{idx} {k} ")).unwrap_or_else(|| panic!("kotlin line `{line}`"));
            verdict("kotlin", name, k, want, (got != "TRAP").then_some(got));
        }
    }
}

#[test]
fn redteam_wgsl_executes() {
    let Some(runner) = tool(&["sal-wgsl-runner", "~/.local/bin/sal-wgsl-runner"], &["--version"]) else { return };
    native("wgsl", WG, |name, src, dir| {
        fs::write(dir.join("shader.wgsl"), emit(src, EmitTarget::Wgsl, name)).expect("write WGSL");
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
#[test]
fn redteam_st_executes() {
    let Some(iec2c) = tool(&["iec2c", "~/.local/bin/iec2c"], &["-v", "-h"]) else { return };
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default());
    let libs = [PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib"), home.join(".local/share/matiec/lib")];
    let Some(lib) = libs.into_iter().find(|d| d.join("C/iec_std_lib.h").is_file()) else { return };
    native("st", ST, |name, src, dir| {
        let st = emit(src, EmitTarget::St, name);
        let out_dir = dir.join("out");
        fs::create_dir_all(&out_dir).and_then(|()| fs::write(dir.join("prog.st"), &st)).expect("write ST");
        checked(Command::new(&iec2c).args(["-f", "-l", "-p", "-I"]).arg(&lib).arg("-T").arg(&out_dir).arg(dir.join("prog.st")), &format!("iec2c `{name}`\n{st}"));
        let pous = fs::read_to_string(out_dir.join("POUS.c")).expect("POUS.c");
        let c_fn = pous.lines().find_map(|l| {
            let (ty, rest) = l.trim_start().trim_start_matches("static ").split_once(' ')?;
            let fname = rest.split_once('(')?.0.trim();
            (matches!(ty, "LINT" | "DINT") && fname.trim_start_matches('_').eq_ignore_ascii_case("entry")).then(|| fname.to_string())
        }).unwrap_or_else(|| panic!("no ENTRY in POUS.c for `{name}`:\n{pous}"));
        let accessor = if lib.join("C/accessor.h").is_file() { "#include \"accessor.h\"\n" } else { "" };
        let main = format!("#include \"iec_std_lib.h\"\n{accessor}#include \"POUS.h\"\n#include \"POUS.c\"\n#include <stdio.h>\n#include <stdlib.h>\n\
            TIME __CURRENT_TIME;\nBOOL __DEBUG;\nint main(int argc, char **argv) {{\n  (void)argc;\n  BOOL eno = 0, fault = 0; DINT code = 0;\n\
            long long v = (long long){c_fn}(1, &eno, (DINT)atoi(argv[1]), &fault, &code);\n  if (fault) return 3;\n  printf(\"%lld\\n\", v);\n  return 0;\n}}\n");
        let inc = format!("-I{}", lib.join("C").display());
        compiled(&out_dir, "main.c", main, Path::new("cc"), &["-O1", "-w", &inc, &format!("-I{}", out_dir.display())])
    }, |b, k| run_with(b, None, k));
}

const FFI: &str = "namespace ffi
  extern function hostTwice(x: Int) returns Int effects [ffi]
end
namespace bank
  function open(x: Int) returns Int effects [ffi]
    return ffi::hostTwice(x) + 1
  end
end
";

/// `sal emit c --header` names `bank::open` exactly like the Cranelift AOT object, keeps the
/// extern's bare C name, and both the emitted C and the AOT object link against one driver.
#[test]
fn redteam_c_header_links_against_aot_namespaced_symbols() {
    let module = check_sal(FFI);
    let symbol = sal_codegen::mir::mangle_symbol("bank::open");
    assert_eq!(symbol, "sal_ns_4bank4open");
    let header = emit_c_with_options(&module, CEmitOptions { emit_header: true, fault_flag: false }).expect("C header");
    assert!(header.contains(&format!("{symbol}(")), "{header}");
    assert!(header.contains("hostTwice(") && !header.contains("ffi"), "extern keeps its bare C name:\n{header}");
    let driver = format!("{header}\nint64_t hostTwice(int64_t x) {{ return 2 * x; }}\n#include <stdio.h>\nint main(void) {{\n  printf(\"%lld\\n\", (long long){symbol}(20));\n  return 0;\n}}\n");
    let (_dir, exe) = compile_and_link_aot(&module, &driver, "p111rt_header_aot", None);
    let out = checked(&mut Command::new(&exe), "AOT + C header driver");
    assert_eq!(out.trim(), "41");
    let dir = TempDir::new("p111rt_header_c");
    let source = format!("{}\nint64_t hostTwice(int64_t x) {{ return 2 * x; }}\n#include <stdio.h>\nint main(void) {{\n  printf(\"%lld\\n\", (long long){symbol}(20));\n  return 0;\n}}\n", emit(FFI, EmitTarget::C, "ffi"));
    let bin = compiled(dir.path(), "prog.c", source, Path::new("cc"), &["-std=c11", "-Wall", "-Wextra", "-Werror"]);
    assert_eq!(checked(&mut Command::new(&bin), "emitted C").trim(), "41");
}
