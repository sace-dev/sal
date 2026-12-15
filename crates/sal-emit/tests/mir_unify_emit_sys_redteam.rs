//! SAL-MIR unification red-team regressions for the systems emitters (`mir_common`, C11, Rust
//! 2024, WGSL, PLC Structured Text). Every emitted program is checked by the real toolchain
//! (`cc -std=c11 -Werror`, `rustc -D warnings`, Naga via `sal-wgsl-runner`, MatIEC `iec2c`);
//! a missing optional tool skips only its own assertions.

mod common;

use common::{TempDir, check_sal};
use sal_emit::{EmitTarget, emit_module};
use sal_core::parse_module;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// The emitted text, or the panic message naming the target and case.
fn emit(src: &str, target: EmitTarget, label: &str) -> String {
    emit_module(&check_sal(src), target).unwrap_or_else(|e| panic!("emit {target:?} `{label}`: {e}"))
}

/// The `Unsupported` message for `src` (parsed only: emitters see unchecked modules too).
fn rejected(src: &str, target: EmitTarget) -> String {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    match emit_module(&module, target) {
        Ok(code) => panic!("{target:?} accepted:\n{src}\n---\n{code}"),
        Err(e) => e.to_string(),
    }
}

/// `~/.local/bin/<name>` or `<name>` on `PATH`, if it answers `probe`.
fn tool(name: &str, probe: &str) -> Option<PathBuf> {
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default());
    [home.join(".local/bin").join(name), PathBuf::from(name)].into_iter().find(|c| Command::new(c).arg(probe).output().is_ok_and(|o| o.status.success()))
}

/// Runs `cmd`, killing it after `secs` seconds (`None`: it hung).
fn run_bounded(cmd: &mut Command, secs: u64) -> Option<Output> {
    let mut child = cmd.stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn().unwrap_or_else(|e| panic!("spawn: {e}"));
    let start = Instant::now();
    while child.try_wait().ok().flatten().is_none() {
        if start.elapsed() > Duration::from_secs(secs) {
            let _ = child.kill();
            return None;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    child.wait_with_output().ok()
}

fn text(b: &[u8]) -> String { String::from_utf8_lossy(b).into_owned() }

// ---------------------------------------------------------------- mir_common (P1-1)

/// `gate_mir` gates `unit` bases: a `List` / `Own` / `Bytes` unit no longer slips past it.
#[test]
fn p1_1_gate_mir_rejects_unit_bases_outside_the_target() {
    let body = "function z() returns Int\n  return 0\nend\n";
    for unit in ["List<Int64>", "Own<Int64>", "Bytes"] {
        let src = format!("unit Bad1: {unit}\n{body}");
        let err = rejected(&src, EmitTarget::C);
        assert!(err.contains("unit `Bad1`"), "C {unit}: {err}");
        // Rust (which lowers `Bytes`) and ST report the gate failure as the heap-runtime cause.
        for target in [EmitTarget::Rust, EmitTarget::St].into_iter().filter(|t| unit != "Bytes" || *t == EmitTarget::St) {
            let err = rejected(&src, target);
            assert!(err.contains("unit `Bad1`") || err.contains("heap runtime"), "{target:?} {unit}: {err}");
        }
    }
}

// ---------------------------------------------------------------- WGSL (P0-1, P0-3, P2-1, P2-2)

/// Emits `src` as WGSL, appends `fn sys_case() -> i32 { return <call>; }`, and runs it through
/// Naga (`sal-wgsl-runner`): `Some(Ok(result))`, `Some(Err(()))` on a fault, `None` without the
/// runner. A hung shader fails the test.
fn wgsl_run(src: &str, label: &str, call: &str) -> Option<Result<i64, ()>> {
    let runner = tool("sal-wgsl-runner", "--version")?;
    let dir = TempDir::new(&format!("mir_sys_wgsl_{label}"));
    let path = dir.path().join("shader.wgsl");
    fs::write(&path, format!("{}\nfn sys_case() -> i32 {{\n    return {call};\n}}\n", emit(src, EmitTarget::Wgsl, label))).expect("write WGSL");
    let out = run_bounded(Command::new(&runner).arg(&path).args(["--entry", "sys_case"]), 30).unwrap_or_else(|| panic!("WGSL `{label}` hung"));
    let stdout = text(&out.stdout);
    if !out.status.success() {
        assert!(stdout.contains("FAULT=1") || text(&out.stderr).contains("fault"), "WGSL `{label}` failed:\n{stdout}\n{}", text(&out.stderr));
        return Some(Err(()));
    }
    let value = stdout.split_whitespace().find_map(|w| w.strip_prefix("RESULT=")).and_then(|v| v.parse().ok());
    Some(Ok(value.unwrap_or_else(|| panic!("WGSL `{label}` output: {stdout}"))))
}

/// Untyped `assertEq(2 + 2, 4)` temporaries and literal `for` ranges narrow to `i32`.
#[test]
fn p0_3_wgsl_narrows_untyped_temporaries_and_ranges() {
    let src = "function entry(k: Int32) returns Int32\n  assertEq(2 + 2, 4)\n  var acc: Int32 = k\n  for i in 0..4\n    acc = acc + (i as Int32)\n  end\n  return acc\nend\n";
    let wgsl = emit(src, EmitTarget::Wgsl, "narrow");
    assert!(!wgsl.contains("Int64") && wgsl.contains("var i: i32 = 0;"), "{wgsl}");
    if let Some(got) = wgsl_run(src, "narrow", "entry(10)") {
        assert_eq!(got, Ok(16));
    }
}

/// Aliased `read` / `take` arguments fail closed on WGSL like every other emitter.
#[test]
fn p0_1_wgsl_rejects_value_aliasing_of_edit_and_take_places() {
    let prelude = "record Account\n  balance: Int32\nend\nrecord Bank\n  low: Account\n  high: Account\nend\n\
        function peek(edit a: Account, b: Bank) returns Unit\n  a.balance = b.high.balance\n  return Unit\nend\n\
        function eat(take b: Bank, a: Account) returns Int32\n  return b.low.balance + a.balance\nend\n";
    for call in ["peek(edit bank.low, bank)\n  return 0", "return eat(take bank, bank.high)"] {
        let src = format!("{prelude}function entry(k: Int32) returns Int32\n  var bank = Bank(low: Account(balance: k), high: Account(balance: 2))\n  {call}\nend\n");
        let err = rejected(&src, EmitTarget::Wgsl);
        assert!(err.contains("aliased"), "{call}: {err}");
    }
}

/// `x / -0.0` is an infinity whose sign is the XOR of the operand signs.
#[test]
fn p2_1_wgsl_div_by_negative_zero_flips_the_infinity_sign() {
    let src = "function entry(k: Int32, a: Float32) returns Int32\n  let z: Float32 = -(k as Float32)\n  let r: Float32 = a / z\n  if r < 0.0\n    return 1\n  end\n  return 2\nend\n";
    let wgsl = emit(src, EmitTarget::Wgsl, "negzero");
    assert!(wgsl.contains("((bitcast<u32>(a) ^ bitcast<u32>(b)) & 0x80000000u) != 0u"), "{wgsl}");
    if let Some(got) = wgsl_run(src, "negzero", "entry(0, 1.0) * 10 + entry(0, -1.0)") {
        assert_eq!(got, Ok(12), "1/-0 must be -inf, -1/-0 must be +inf");
    }
}

/// A faulting callee unwinds its caller instead of spinning a loop on its zeroed result.
#[test]
fn p2_2_wgsl_faulting_callee_unwinds_caller_loops() {
    let src = "function step(x: Int32) returns Int32\n  return 1 / x\nend\nfunction entry(k: Int32) returns Int32\n  var i: Int32 = 0\n  while i < 10\n    i = i + step(k)\n  end\n  return i\nend\n";
    let wgsl = emit(src, EmitTarget::Wgsl, "unwind");
    assert!(wgsl.contains("step(k));\n        if (sal_fault != 0u) { return 0i; }"), "{wgsl}");
    if let Some(got) = wgsl_run(src, "unwind", "entry(1)") {
        assert_eq!(got, Ok(10));
    }
    if let Some(got) = wgsl_run(src, "unwind_fault", "entry(0)") {
        assert_eq!(got, Err(()));
    }
}

// ---------------------------------------------------------------- C11 (P0-10, P1-6, P2-4)

/// Writes `source` to `dir/file`, compiles it with `compiler args.. file -o prog`, then runs
/// `prog <arg>` for each argument and returns the trimmed stdout lines.
fn build_run(dir: &Path, file: &str, source: &str, (compiler, args): (&Path, &[&str]), runs: &[&str]) -> Vec<String> {
    let (src, bin) = (dir.join(file), dir.join("prog"));
    fs::write(&src, source).expect("write source");
    let out = Command::new(compiler).args(args).arg(&src).arg("-o").arg(&bin).output().unwrap_or_else(|e| panic!("spawn {}: {e}", compiler.display()));
    assert!(out.status.success(), "{} {file}:\n{source}\n{}", compiler.display(), text(&out.stderr));
    runs.iter().map(|arg| {
        let out = Command::new(&bin).arg(arg).output().unwrap_or_else(|e| panic!("run: {e}"));
        assert!(out.status.success(), "{file} {arg} failed: {}", text(&out.stderr));
        text(&out.stdout).trim().to_string()
    }).collect()
}

const C_CASES: &str = "choice C\n  A\n  B\nend\nrecord G\n  cells: Array<Array<Int32, 2>, 3>\nend\n\
function name(c: C) returns String\n  return match c\n    case A\n      \"a\"\n    case B\n      \"bc\"\n  end\nend\n\
function inner(a: Array<Array<Int32, 2>, 3>) returns Int32\n  return 7\nend\n\
function viaRead(g: G) returns Int32\n  return inner(g.cells)\nend\n\
function viaEdit(edit g: G) returns Int32\n  return inner(g.cells) + 1\nend\n\
function twice(u: UInt32) returns UInt32\n  return u * 2\nend\n\
function entry(k: Int) returns Int\n  let n = twice((k - 1) as UInt32) as Int\n  if k > 0\n    return stringLength(name(A)) * 10 + n\n  end\n  return stringLength(name(B)) * 10 + n\nend\n";

/// `String` zero values are `""` (never `NULL`), and 2-D `read` array parameters accept both
/// `const` (a `read` record field) and mutable rows under `cc -std=c11 -Werror`.
#[test]
fn p0_10_p1_6_c11_string_zero_and_2d_read_arrays_compile_and_run() {
    let c = emit(C_CASES, EmitTarget::C, "c_cases");
    assert!(!c.contains("(const char*)0") && c.contains("= \"\";"), "{c}");
    assert!(c.contains("int32_t inner(int32_t a[3][2])") && c.contains("inner((int32_t (*)[2])("), "{c}");
    assert!(c.contains("sal_neg_u32(uint32_t a) { if (a != 0)"), "unsigned negation helper:\n{c}");
    let dir = TempDir::new("mir_sys_c11");
    let main = "#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {\n  (void)argc;\n  printf(\"%lld\\n\", (long long)entry(atoll(argv[1])));\n  return 0;\n}\n";
    let cc = (Path::new("cc"), &["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"][..]);
    assert_eq!(build_run(dir.path(), "prog.c", &format!("{c}\n{main}"), cc, &["1", "2"]), ["10", "12"]);
}

/// Unsigned `-u` fails closed cleanly (`SAL-MIR` rejects it before any printer runs).
#[test]
fn p2_4_c11_unsigned_negation_fails_closed_cleanly() {
    let err = rejected("function neg(u: UInt32) returns UInt32\n  return -u\nend\n", EmitTarget::C);
    assert!(err.contains("negate"), "{err}");
}

// ---------------------------------------------------------------- Rust 2024 (P0-9)

const RS_CASES: &str = "record P\n  a: Int\n  b: Int\nend\n\
function pick(a: Slice<Int64>, b: Slice<Int64>, c: Bool) returns Slice<Int64>\n  if c\n    return a\n  end\n  return b\nend\n\
function sum2(x: P, y: P) returns Int\n  return x.a + y.b\nend\n\
function viaEdit(edit p: P) returns Int\n  return sum2(p, p)\nend\n\
function bump(edit p: P) returns Int\n  p.a = p.a + 1\n  return p.a\nend\n\
function foo(x: P, n: Int) returns Int\n  return x.a * 100 + n\nend\n\
function bumpA(edit a: Array<Int, 4>) returns Int\n  arraySet(edit a, 0, 3)\n  return 1\nend\n\
function entry(k: Int) returns Int\n  var p = P(a: k, b: 2)\n  var arr = [10, 20, 30, 40]\n  let x = [1, 2, 3]\n  let y = [4, 5]\n\
  let s = pick(asSlice(x), asSlice(y), k > 1)\n  let r = foo(p, bump(edit p))\n  let g = arrayGet(arr, bumpA(edit arr))\n\
  return sliceGet(s, 0) * 1000000 + r * 1000 + viaEdit(edit p) * 10 + g\nend\n";

/// Two-slice `pick` names `'a`, `sum2(p, p)` reborrows `&*p`, and `foo(p, bump(edit p))`
/// snapshots `p` first (the left-to-right value), all under `rustc -D warnings`.
#[test]
fn p0_9_rust_lifetimes_reborrows_and_edit_snapshots_compile_and_run() {
    // Parsed only: `sal-core` rejects `foo(p, bump(edit p))`, but emitters must still be sound.
    let module = parse_module(RS_CASES).unwrap_or_else(|e| panic!("parse: {e}"));
    let rs = emit_module(&module, EmitTarget::Rust).unwrap_or_else(|e| panic!("emit Rust: {e}"));
    assert!(rs.contains("pub fn pick<'a>(a: &'a [i64], b: &'a [i64], c: bool) -> &'a [i64]"), "{rs}");
    assert!(rs.contains("sum2(&*p, &*p)") && rs.contains("let __sal_h0 = (p).clone(); foo(&__sal_h0, bump(&mut p))"), "{rs}");
    let dir = TempDir::new("mir_sys_rust");
    let main = "fn main() {\n    let k: i64 = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(0);\n    println!(\"{}\", entry(k));\n}\n";
    let rustc = PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()));
    let got = build_run(dir.path(), "prog.rs", &format!("{rs}\n{main}"), (&rustc, &["--edition", "2024", "-D", "warnings"]), &["1", "2"]);
    assert_eq!(got, ["4102060", "1203070"]);
    let err = rejected("function mk(a: Array<Int64, 2>) returns Slice<Int64>\n  return asSlice(a)\nend\n", EmitTarget::Rust);
    assert!(err.contains("without borrowing"), "{err}");
}

// ---------------------------------------------------------------- PLC Structured Text (P0-11, P1-7, P2-4)

/// MatIEC's `iec2c` and its library, if installed.
fn matiec() -> Option<(PathBuf, PathBuf)> {
    let iec2c = tool("iec2c", "-v").or_else(|| tool("iec2c", "-h"))?;
    let home = PathBuf::from(std::env::var("HOME").unwrap_or_default());
    let libs = [PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib"), home.join(".local/share/matiec/lib")];
    Some((iec2c, libs.into_iter().find(|d| d.join("C/iec_std_lib.h").is_file())?))
}

/// [`st_exec`] of `src` emitted as ST.
fn st_run(src: &str, label: &str, ks: &[i32]) -> Option<Vec<Result<i64, i64>>> {
    st_exec(&emit(src, EmitTarget::St, label), label, ks)
}

/// Lowers `st` with `iec2c`, links a C driver calling `ENTRY(1, &eno, k, &fault, &code)`, and
/// runs it per `k`: `Ok(result)` or `Err(fault_code)`. `None` without MatIEC.
fn st_exec(st: &str, label: &str, ks: &[i32]) -> Option<Vec<Result<i64, i64>>> {
    let (iec2c, lib) = matiec()?;
    let dir = TempDir::new(&format!("mir_sys_st_{label}"));
    let out_dir = dir.path().join("out");
    fs::create_dir_all(&out_dir).and_then(|()| fs::write(dir.path().join("prog.st"), st)).expect("write ST");
    let lowered = Command::new(&iec2c).args(["-f", "-l", "-p", "-I"]).arg(&lib).arg("-T").arg(&out_dir).arg(dir.path().join("prog.st")).output().expect("spawn iec2c");
    assert!(lowered.status.success(), "iec2c `{label}`:\n{st}\n{}{}", text(&lowered.stdout), text(&lowered.stderr));
    let pous = fs::read_to_string(out_dir.join("POUS.c")).expect("POUS.c");
    let c_fn = pous.lines().find_map(|l| {
        let (_, rest) = l.trim_start().trim_start_matches("static ").split_once(' ')?;
        let name = rest.split_once('(')?.0.trim();
        name.trim_start_matches('_').eq_ignore_ascii_case("entry").then(|| name.to_string())
    }).unwrap_or_else(|| panic!("no ENTRY in POUS.c for `{label}`:\n{pous}"));
    let accessor = if lib.join("C/accessor.h").is_file() { "#include \"accessor.h\"\n" } else { "" };
    let main = format!("#include \"iec_std_lib.h\"\n{accessor}#include \"POUS.h\"\n#include \"POUS.c\"\n#include <stdio.h>\n#include <stdlib.h>\n\
        TIME __CURRENT_TIME;\nBOOL __DEBUG;\nint main(int argc, char **argv) {{\n  (void)argc;\n  BOOL eno = 0, fault = 0; DINT code = 0;\n\
        long long v = (long long){c_fn}(1, &eno, (DINT)atoi(argv[1]), &fault, &code);\n  if (fault) {{ printf(\"F%d\\n\", (int)code); return 0; }}\n  printf(\"%lld\\n\", v);\n  return 0;\n}}\n");
    let (inc, out_inc) = (format!("-I{}", lib.join("C").display()), format!("-I{}", out_dir.display()));
    let runs: Vec<String> = ks.iter().map(i32::to_string).collect();
    let lines = build_run(&out_dir, "main.c", &main, (Path::new("cc"), &["-O1", "-w", &inc, &out_inc]), &runs.iter().map(String::as_str).collect::<Vec<_>>());
    Some(lines.iter().map(|l| l.strip_prefix('F').map_or_else(|| Ok(l.parse().unwrap_or(i64::MIN)), |c| Err(c.parse().unwrap_or(-1)))).collect())
}

/// Float -> integer casts pin `TRUNC` to a 64-bit `LINT` / `ULINT` target (an untyped `TRUNC` is a
/// `DINT` on many PLCs): 64-bit, unsigned, `REAL`, and narrow targets truncate toward zero.
#[test]
fn p0_11_st_float_casts_truncate_at_full_width() {
    let src = "function entry(k: Int32) returns Int\n  let f: Float = 5000000000.75 * (k as Float)\n  let u: Float = 18000000000000000000.5 * (k as Float)\n\
        let g: Float32 = -2.75 * (k as Float32)\n  let s: Float = 100.9 * (k as Float)\n  let z: Float = -0.5 * (k as Float)\n\
        return (f as Int) + ((u as UInt64) / 1000000000) as Int + (g as Int) * 1000 + (s as Int8) as Int + (z as UInt8) as Int\nend\n";
    let st = emit(src, EmitTarget::St, "trunc");
    assert!(st.contains("SAL_LREAL_TO_LINT := TRUNC(v);") && st.contains("SAL_LREAL_TO_ULINT := TRUNC(v);"), "{st}");
    assert!(st.contains("    t : LINT;") && st.contains("    t := TRUNC(v);\n    SAL_LREAL_TO_SINT := LINT_TO_SINT(t);"), "{st}");
    assert!(st.contains("    t : ULINT;") && st.contains("SAL_LREAL_TO_USINT := ULINT_TO_USINT(t);"), "{st}");
    if let Some(got) = st_run(src, "trunc", &[1, 0, -1]) {
        assert_eq!(got, [Ok(5_000_000_000 + 18_000_000_000 - 2000 + 100), Ok(0), Err(3)]);
    }
}

/// `match` on `Bool` lowers to `IF` / `ELSE` (no PLC `CASE` takes a `BOOL` selector), a `CASE`
/// without a wildcard faults in `ELSE`, and an `and` whose right side divides stays lazy.
#[test]
fn p0_11_st_bool_match_case_else_fault_and_lazy_division() {
    let src = "choice Mode\n  Idle\n  Run\nend\n\
        function pick(m: Mode, flag: Bool) returns Int32\n  var acc: Int32 = 0\n  match m\n    case Idle\n      acc = 1\n    case Run\n      acc = 2\n  end\n\
          match flag\n    case true\n      acc = acc + 10\n    case false\n      acc = acc + 20\n  end\n  return acc\nend\n\
        function entry(k: Int32) returns Int32\n  let f: Float = k as Float\n  if k != 0 and 10.0 / f > 1.0\n    return pick(Run, k > 2)\n  end\n  return pick(Idle, false)\nend\n";
    let st = emit(src, EmitTarget::St, "cases");
    assert!(st.contains("IF flag THEN") && !st.contains("CASE flag OF"), "{st}");
    assert!(st.contains("ELSE\n        SAL_FAULT := TRUE;\n        SAL_FAULT_CODE := 4;\n        RETURN;\n    END_CASE;"), "{st}");
    assert!(!st.contains(" AND (10.0 / "), "division evaluated eagerly:\n{st}");
    if let Some(got) = st_run(src, "cases", &[0, 1, 3, 20]) {
        assert_eq!(got, [Ok(21), Ok(22), Ok(12), Ok(21)]);
    }
}

/// Types, functions, and enumerators share one case-insensitive ST scope (MatIEC fails on each
/// collision); emitter-reserved names are rejected too. A variant name two choices share
/// (`Red` / `RED`) is no collision: each becomes `<Type>_<Variant>`.
#[test]
fn p1_7_st_rejects_case_insensitive_module_scope_collisions() {
    let body = "function entry(k: Int32) returns Int32\n  return k\nend\n";
    for (decls, needle) in [
        ("record Alpha\n  x: Int32\nend\nfunction alpha() returns Int32\n  return 1\nend\n", "function `alpha`"),
        ("choice Mode\n  Idle\n  Run\nend\nfunction idle() returns Int32\n  return 1\nend\n", "function `idle`"),
        ("choice Color\n  Red\n  Green\nend\nchoice Light\n  COLOR\n  Off\nend\n", "variant `COLOR`"),
        ("function sal_res() returns Int32\n  return 1\nend\n", "reserved"),
    ] {
        let err = rejected(&format!("{decls}{body}"), EmitTarget::St);
        assert!(err.contains(needle), "{decls}: {err}");
    }
    let shared = format!("choice Color\n  Red\n  Green\nend\nchoice Light\n  RED\n  Off\nend\n{body}");
    let module = parse_module(&shared).unwrap_or_else(|e| panic!("parse: {e}"));
    let st = emit_module(&module, EmitTarget::St).unwrap_or_else(|e| panic!("emit ST: {e}"));
    assert!(st.contains("TYPE Color : (Color_Red, Green);") && st.contains("TYPE Light : (Light_RED, Off);"), "{st}");
}

/// `Bool <-> Int` casts lower to `BOOL_TO_<int>` and `<> 0` (parsed only: `sal-core` rejects
/// them, but an unchecked module must still emit sound ST).
#[test]
fn p2_4_st_bool_int_casts() {
    let src = "function entry(k: Int32) returns Int\n  let b: Bool = k as Bool\n  let n: Int = (k > 1) as Int\n  return (b as Int) * 10 + n\nend\n";
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    let st = emit_module(&module, EmitTarget::St).unwrap_or_else(|e| panic!("emit ST: {e}"));
    assert!(st.contains("BOOL_TO_LINT(") && st.contains(" <> 0)"), "{st}");
    if let Some(got) = st_exec(&st, "boolcast", &[0, 1, 5]) {
        assert_eq!(got, [Ok(0), Ok(10), Ok(11)]);
    }
}
