//! Live regression tests for the SAL-MIR red-team findings in the Swift 6, Kotlin/JVM 21 and
//! JS ES2022 emitters: each program is emitted from `SAL-MIR`, compiled and run on `swiftc`,
//! `kotlinc` + `java`, or `node`, and the fail-closed cases are asserted as emit errors.

mod common;

use common::{TempDir, check_sal, node_available};
use sal_emit::{EmitError, EmitTarget, emit_module};
use sal_core::ast::Module;
use sal_core::parse_module;
use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};

/// The first candidate whose `<flag>` probe succeeds.
fn find_tool(cands: &[&str], flag: &str) -> Option<PathBuf> {
    let home = std::env::var("HOME").unwrap_or_default();
    cands.iter().map(|c| PathBuf::from(c.replace('~', &home))).find(|c| Command::new(c).arg(flag).output().is_ok_and(|o| o.status.success()))
}

/// Parses without the checker (the MIR emitters must still fail closed or trap soundly).
fn unchecked(src: &str) -> Module {
    parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
}

fn emit(module: &Module, target: EmitTarget) -> String {
    emit_module(module, target).unwrap_or_else(|e| panic!("emit {target:?} failed: {e}"))
}

fn emit_err(module: &Module, target: EmitTarget) -> String {
    match emit_module(module, target) {
        Ok(out) => panic!("{target:?} must fail closed, got:\n{out}"),
        Err(EmitError::Unsupported { construct, .. }) => construct,
    }
}

/// Runs `bin args..` per case: `Ok(stdout)` on success, `Err(())` when it traps.
fn run_cases(cmd: &[&std::ffi::OsStr], cases: &[&str]) -> Vec<Result<String, ()>> {
    cases.iter().map(|case| {
        let out: Output = Command::new(cmd[0]).args(&cmd[1..]).arg(case).output().expect("spawn program");
        if out.status.success() { Ok(String::from_utf8_lossy(&out.stdout).trim().to_string()) } else { Err(()) }
    }).collect()
}

/// Compiles `module` + a `switch CommandLine.arguments[1]` driver with `swiftc` and runs `cases`.
fn run_swift(tag: &str, module: &Module, driver: &str, cases: &[&str]) -> Vec<Result<String, ()>> {
    let swiftc = find_tool(&["swiftc", "~/.local/bin/swiftc"], "--version").expect("swiftc must be installed");
    let src = format!("{}\n// --- Driver ---\n{driver}\n", emit(module, EmitTarget::Swift));
    let dir = TempDir::new(&format!("redteam_sw_{tag}"));
    let (src_path, bin) = (dir.path().join("main.swift"), dir.path().join("main_bin"));
    fs::write(&src_path, &src).expect("write swift");
    let c = Command::new(&swiftc).arg(&src_path).arg("-o").arg(&bin).output().expect("spawn swiftc");
    assert!(c.status.success(), "{tag}: swiftc failed:\n{src}\n{}", String::from_utf8_lossy(&c.stderr));
    run_cases(&[bin.as_os_str()], cases)
}

/// Compiles `module` + a `main(args)` driver with `kotlinc` and runs `cases` on `java -jar`.
fn run_kotlin(tag: &str, module: &Module, driver: &str, cases: &[&str]) -> Vec<Result<String, ()>> {
    let kotlinc = find_tool(&["kotlinc", "~/.local/bin/kotlinc"], "-version").expect("kotlinc must be installed");
    let src = format!("{}\n// --- Driver ---\n{driver}\n", emit(module, EmitTarget::Kotlin));
    let dir = TempDir::new(&format!("redteam_kt_{tag}"));
    let (src_path, jar) = (dir.path().join("Main.kt"), dir.path().join("main.jar"));
    fs::write(&src_path, &src).expect("write kotlin");
    let c = Command::new(&kotlinc).arg(&src_path).args(["-include-runtime", "-d"]).arg(&jar).output().expect("spawn kotlinc");
    assert!(c.status.success(), "{tag}: kotlinc failed:\n{src}\n{}", String::from_utf8_lossy(&c.stderr));
    run_cases(&["java".as_ref(), "-jar".as_ref(), jar.as_os_str()], cases)
}

/// Runs the emitted ES module with `harness` appended in the same module scope (so it reaches the
/// runtime helpers too) on `node`; the harness reads its case from `arg`.
fn run_js(tag: &str, module: &Module, harness: &str, cases: &[&str]) -> Vec<Result<String, ()>> {
    assert!(node_available(), "node must be installed");
    let js = format!("{}\n// --- Harness ---\nconst arg = process.argv[2];\n{harness}\n", emit(module, EmitTarget::Js));
    let dir = TempDir::new(&format!("redteam_js_{tag}"));
    let path = dir.path().join("mod.mjs");
    fs::write(&path, &js).expect("write mod.mjs");
    let chk = Command::new("node").arg("--check").arg(&path).output().expect("spawn node");
    assert!(chk.status.success(), "{tag}: node --check failed:\n{js}\n{}", String::from_utf8_lossy(&chk.stderr));
    run_cases(&["node".as_ref(), path.as_os_str()], cases)
}

/// `String` order by unsigned UTF-8 bytes on every target: `cmpCode` packs `<` `<=` `>` `>=`
/// as bits 1 / 2 / 4 / 8. `U+FF61` sorts *before* `U+1F600` in UTF-8 but after it in UTF-16.
const CMP_SAL: &str = "\
function cmpCode(a: String, b: String) returns Int\n  effects none\ndo\n  let mut r: Int = 0\n\
  if a < b\n    r = r + 1\n  end\n  if a <= b\n    r = r + 2\n  end\n  if a > b\n    r = r + 4\n  end\n  if a >= b\n    r = r + 8\n  end\n  return r\nend\n\
function strSuite() returns Int\n  effects none\ndo\n\
  return cmpCode(\"ab\", \"abc\") * 1000000 + cmpCode(\"b\", \"b\") * 10000 + cmpCode(\"\u{e9}\", \"z\") * 100 + cmpCode(\"\u{ff61}\", \"\u{1f600}\")\nend\n";

/// `strSuite()` when every comparison follows unsigned UTF-8 byte order.
const CMP_EXPECTED: &str = "3101203";

/// A record with a `Bytes` field (`[UInt8]` in Swift, `ByteArray` in Kotlin; JS fails closed).
const BYTES_SAL: &str = "record Frame\n  tag: UInt8\n  raw: Bytes\nend\n\
function frameTag(f: Frame) returns Int\n  effects none\ndo\n  return f.tag as Int\nend\n";

const SWIFT_SAL: &str = "\
function wideU() returns Int\n  effects none\ndo\n  let mut n: Int = 0\n  let lo: UInt64 = 0\n  let hi: UInt64 = 9223372036854775808\n\
  for i in lo..hi\n    n = n + 1\n    if n == 3\n      break\n    end\n  end\n  return n\nend\n\
function wideI() returns Int\n  effects none\ndo\n  let mut n: Int = 0\n  for i in -1..9223372036854775807\n    n = n + 1\n    if n == 4\n      break\n    end\n  end\n\
  for j in 9223372036854775800..9223372036854775807\n    if j == 9223372036854775801\n      continue\n    end\n    n = n + 10\n  end\n  return n\nend\n\
function tag(edit log: Int, k: Int, s: String) returns String\n  effects none\ndo\n  log = log * 10 + k\n  return s\nend\n\
function strOrder() returns Int\n  effects none\ndo\n  let mut log: Int = 0\n  let mut r: Int = 0\n\
  if tag(edit log, 1, \"b\") > tag(edit log, 2, \"a\")\n    r = r + 1\n  end\n\
  if tag(edit log, 3, \"a\") <= tag(edit log, 4, \"b\")\n    r = r + 10\n  end\n\
  if tag(edit log, 5, \"é\") > tag(edit log, 6, \"z\")\n    r = r + 100\n  end\n\
  if tag(edit log, 7, \"ab\") < tag(edit log, 8, \"abc\") and tag(edit log, 9, \"b\") >= tag(edit log, 0, \"b\")\n    r = r + 1000\n  end\n\
  return log * 10000 + r\nend\n";

const SWIFT_DRIVER: &str = "switch CommandLine.arguments[1] {\ncase \"wideU\": print(wideU())\ncase \"wideI\": print(wideI())\ncase \"str\": print(strOrder())\n\
case \"cmp\": print(strSuite())\n\
case \"bytes\": print(\"\\(frameTag(Frame(tag: 7, raw: [1, 2]))),\\(Frame(tag: 1, raw: [1]).salEq(Frame(tag: 1, raw: [1])))\")\ncase \"match\": print(pick(1))\ncase \"miss\": print(pick(5))\ndefault: fatalError()\n}\n";

/// A non-exhaustive `Int` match (only reachable without the checker) must trap, not fall through.
const NON_EXHAUSTIVE: &str = "function pick(n: Int) returns Int\n  effects none\ndo\n  let mut r: Int = 7\n  match n\n    case 0\n      r = 1\n    case 1\n      r = 2\n  end\n  return r\nend\n";

#[test]
fn swift_take_aliasing_and_unsigned_negation_fail_closed() {
    let take = "record Bank\n  high: Int\n  low: Int\nend\n\
function eat(take b: Bank, h: Int) returns Int\n  effects none\ndo\n  return b.low + h\nend\n\
function bad() returns Int\n  effects none\ndo\n  let bank = Bank(high: 1, low: 2)\n  return eat(take bank, bank.high)\nend\n\
function bad2() returns Int\n  effects none\ndo\n  let bank = Bank(high: 1, low: 2)\n  return eat(take bank, bank.high) + 0\nend\n";
    assert!(emit_err(&unchecked(take), EmitTarget::Swift).contains("aliased"));
    let flipped = take.replace("eat(take b: Bank, h: Int)", "eat(h: Int, take b: Bank)").replace("eat(take bank, bank.high)", "eat(bank.high, take bank)");
    assert!(emit_err(&unchecked(&flipped), EmitTarget::Swift).contains("aliased"));
    let ok = check_sal("record Bank\n  high: Int\n  low: Int\nend\n\
function eat(take b: Bank, h: Int) returns Int\n  effects none\ndo\n  return b.low + h\nend\n\
function good() returns Int\n  effects none\ndo\n  let bank = Bank(high: 1, low: 2)\n  let other = Bank(high: 3, low: 4)\n  return eat(take bank, other.high)\nend\n");
    assert!(emit(&ok, EmitTarget::Swift).contains("eat(bank, other.high)"));
    // `-u` on an unsigned integer never reaches a printer as a miscompile: MIR rejects it.
    let neg = unchecked("function negu(u: UInt32) returns UInt32\n  effects none\ndo\n  return -u\nend\n");
    for t in [EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Js] {
        assert!(emit_err(&neg, t).contains("negate"), "{t:?}");
    }
}

#[test]
fn swift_wide_ranges_string_order_and_non_exhaustive_match_trap() {
    check_sal(&format!("{SWIFT_SAL}{CMP_SAL}{BYTES_SAL}"));
    let m = unchecked(&format!("{SWIFT_SAL}{CMP_SAL}{BYTES_SAL}{NON_EXHAUSTIVE}"));
    let res = run_swift("wide_str_match", &m, SWIFT_DRIVER, &["wideU", "wideI", "str", "match", "miss", "cmp", "bytes"]);
    assert_eq!(res[0], Ok("3".to_string()), "UInt64 0..2^63 range");
    assert_eq!(res[1], Ok("64".to_string()), "Int64 -1..Int64.max range");
    assert_eq!(res[2], Ok("12345678901111".to_string()), "String order: left-to-right calls, UTF-8 byte order");
    assert_eq!(res[3], Ok("2".to_string()));
    assert_eq!(res[4], Err(()), "non-exhaustive match must trap");
    assert_eq!(res[5], Ok(CMP_EXPECTED.to_string()), "UTF-8 String order");
    assert_eq!(res[6], Ok("7,true".to_string()), "Bytes record field");
}

/// A `match` arm whose only statement is a self-assignment prints no Swift line (Swift rejects
/// `r = r`), so the `case` must still get a `break`.
const SELF_ASSIGN_ARM: &str = "function pickSelf(n: Int) returns Int\n  effects none\ndo\n  let mut r: Int = 7\n  match n\n    case 0\n      r = r\n    case _\n      r = 2\n  end\n  return r\nend\n";

#[test]
fn swift_match_arm_printing_no_statement_gets_break() {
    let m = check_sal(SELF_ASSIGN_ARM);
    let driver = "switch CommandLine.arguments[1] {\ncase \"zero\": print(pickSelf(0))\ncase \"other\": print(pickSelf(3))\ndefault: fatalError()\n}\n";
    let res = run_swift("self_assign_arm", &m, driver, &["zero", "other"]);
    assert_eq!(res, [Ok("7".to_string()), Ok("2".to_string())], "self-assignment arm keeps `r`");
}

const KOTLIN_SAL: &str = "\
function pickS(c: Bool) returns Int\n  effects none\ndo\n  let a: Array<Int, 3> = [1, 2, 3]\n  let b: Array<Int, 2> = [4, 5]\n\
  let s = if c\n    asSlice(a)\n  else\n    asSlice(b)\n  end\n  return sliceLength(s) + sliceGet(s, 0)\nend\n";

/// `salEq` over `Slice` lists: NaN elements differ, nested arrays and sub-lists compare by value.
const KOTLIN_DRIVER: &str = "fun main(args: Array<String>) {\n    when (args[0]) {\n\
        \"slice\" -> println(pickS(true) + pickS(false) * 10L)\n\
        \"bytes\" -> println(\"${frameTag(Frame(7u.toUByte(), byteArrayOf(1, 2)))},${Frame(1u.toUByte(), byteArrayOf(1)) == Frame(1u.toUByte(), byteArrayOf(1))}\")\n        \"cmp\" -> println(strSuite())\n\
        \"eq\" -> println(\"${salEq(listOf(Double.NaN), listOf(Double.NaN))},${salEq(listOf(arrayOf(1L)), listOf(arrayOf(1L)))},\" +\n\
            \"${salEq(arrayOf(1.0, 2.0).asList().subList(1, 2), arrayOf(2.0).asList())},${salEq(listOf(1L), listOf(2L))}\")\n\
        else -> throw IllegalStateException(\"case\")\n    }\n}\n";

#[test]
fn kotlin_branch_slices_string_order_and_slice_equality_execute() {
    let m = check_sal(&format!("{KOTLIN_SAL}{CMP_SAL}{BYTES_SAL}"));
    let res = run_kotlin("slice_cmp_eq", &m, KOTLIN_DRIVER, &["slice", "cmp", "eq", "bytes"]);
    assert_eq!(res[0], Ok("64".to_string()), "if-expression over two `asSlice` views");
    assert_eq!(res[1], Ok(CMP_EXPECTED.to_string()), "UTF-8 String order");
    assert_eq!(res[2], Ok("false,true,true,false".to_string()), "salEq over List");
    assert_eq!(res[3], Ok("7,true".to_string()), "Bytes record field");
}

#[test]
fn kotlin_extern_order_and_temporary_views_fail_closed() {
    let body = "function useExt() returns Int\n  effects [ffi]\ndo\n  return zeta(1) + alpha(2)\nend\n";
    let (z, a) = ("extern function zeta(x: Int) returns Int effects [ffi]\n", "extern function alpha(x: Int) returns Int effects [ffi]\n");
    let first = emit(&check_sal(&format!("{z}{a}{body}")), EmitTarget::Kotlin);
    let second = emit(&check_sal(&format!("{a}{z}{body}")), EmitTarget::Kotlin);
    let externs = |s: &str| s.lines().filter(|l| l.starts_with("external fun")).map(str::to_string).collect::<Vec<_>>();
    assert_eq!(externs(&first), ["external fun alpha(x: Long): Long", "external fun zeta(x: Long): Long"], "externs sorted by name");
    assert!(first == second, "Kotlin output must not depend on extern source order: {:?}", externs(&second));
    let temp = unchecked("function asTemp() returns Int\n  effects none\ndo\n  let s = asSlice([1, 2, 3])\n  return sliceLength(s)\nend\n");
    assert!(emit_err(&temp, EmitTarget::Kotlin).contains("temporary"));
}

/// `decimal*` builtins; `decSuite(k)` values are the native JIT's (`decimalFromScaled` keeps its
/// scale, arithmetic and literals normalize, an out-of-range scale traps).
const DEC_SAL: &str = "\
function decSuite(k: Int) returns Int\n  effects none\ndo\n\
  if k == 0\n    let a = decimalFromScaled(100, 2)\n    return decimalMantissa(a) * 100 + decimalScale(a)\n  end\n\
  if k == 1\n    let b = decimalAdd(decimalFromScaled(150, 2), decimalFromScaled(5, 1))\n    return decimalMantissa(b) * 100 + decimalScale(b)\n  end\n\
  if k == 2\n    let c = decimalMul(decimalFromScaled(25, 1), decimalFromInt(4))\n    return decimalMantissa(c) * 100 + decimalScale(c)\n  end\n\
  if k == 3\n    let lit: Decimal = 60.00\n    return decimalMantissa(lit) * 100 + decimalScale(lit)\n  end\n\
  if k == 4\n    let mut r: Int = 0\n    if decimalEquals(decimalFromScaled(10, 1), decimalFromScaled(100, 2))\n      r = r + 1\n    end\n\
    if decimalLessThan(decimalFromScaled(5, 1), decimalFromInt(1))\n      r = r + 10\n    end\n\
    return r + 100 * decimalMantissa(decimalSub(decimalFromInt(3), decimalFromScaled(5, 1)))\n  end\n\
  let bad = decimalFromScaled(1, 29)\n  return decimalScale(bad)\nend\n";

/// Host externs: namespaced names resolve to their native symbol, only own `globalThis`
/// properties count, and composite arguments reach the host as copies.
const EXTERN_SAL: &str = "record Pt\n  x: Int\nend\nnamespace ffi\n  extern function hostAdd(x: Int) returns Int effects [ffi]\n\
  extern function hostPoke(p: Pt) returns Int effects [ffi]\n  extern function hostLeak(x: Int) returns Int effects [ffi]\nend\n\
function useHost(x: Int) returns Int\n  effects [ffi]\ndo\n  return ffi::hostAdd(x)\nend\n\
function poke() returns Int\n  effects [ffi]\ndo\n  let p = Pt(x: 1)\n  let r = ffi::hostPoke(p)\n  return r + p.x\nend\n\
function leak() returns Int\n  effects [ffi]\ndo\n  return ffi::hostLeak(1)\nend\n\
function viewLen() returns Int\n  effects none\ndo\n  let a: Array<Int, 3> = [1, 2, 3]\n  let s = subSlice(asSlice(a), 1, 3)\n  return sliceLength(s) * 10 + sliceGet(s, 0)\nend\n";

const JS_HARNESS: &str = "globalThis.hostAdd = (x) => x + 100n;\nglobalThis.hostPoke = (p) => { p.x = 999n; return p.x; };\n\
Object.prototype.hostLeak = () => 1n;\n\
const tagged = (xs, lo, hi) => salTagSlice(salSubSlice(salTagSlice(salSlice(xs)), lo, hi));\n\
const cases = {\n  dec: () => [0n, 1n, 2n, 3n, 4n].map((k) => decSuite(k)).join(\",\"),\n  decBad: () => decSuite(5n),\n\
  cmp: () => strSuite(),\n  match: () => pick(1n),\n  miss: () => pick(5n),\n\
  eq: () => [salEq(tagged([9n, 1n, 2n, 3n], 1, 3), tagged([1n, 2n], 0, 2)), salEq(tagged([NaN], 0, 1), tagged([NaN], 0, 1)),\n\
    salEq(tagged([1n, 2n], 0, 2), tagged([1n, 3n], 0, 2)), salEq(tagged([1n], 0, 1), { b: [1n], o: 0, n: 1 })].join(\",\"),\n\
  host: () => useHost(1n),\n  poke: () => poke(),\n  leak: () => leak(),\n  view: () => viewLen(),\n};\nconsole.log(String(cases[arg]()));\n";

#[test]
fn js_decimals_string_order_slices_match_and_externs_execute() {
    check_sal(&format!("{DEC_SAL}{CMP_SAL}{EXTERN_SAL}"));
    let m = unchecked(&format!("{DEC_SAL}{CMP_SAL}{EXTERN_SAL}{NON_EXHAUSTIVE}"));
    let js = emit(&m, EmitTarget::Js);
    assert!(js.contains("salTagSlice(salSubSlice(") && js.contains("salTagSlice(salSlice("), "emitted views must be tagged");
    let cases = ["dec", "decBad", "cmp", "match", "miss", "eq", "host", "poke", "leak", "view"];
    let res = run_js("dec_cmp_eq_host", &m, JS_HARNESS, &cases);
    assert_eq!(res[0], Ok("10002,200,1000,6000,2511".to_string()), "Decimal builtins (native parity)");
    assert_eq!(res[1], Err(()), "decimalFromScaled scale 29 must trap");
    assert_eq!(res[2], Ok(CMP_EXPECTED.to_string()), "UTF-8 String order");
    assert_eq!(res[3], Ok("2".to_string()));
    assert_eq!(res[4], Err(()), "non-exhaustive match must trap");
    assert_eq!(res[5], Ok("true,false,false,false".to_string()), "salEq over tagged slices");
    assert_eq!(res[6], Ok("101".to_string()), "namespaced extern resolves to its native symbol");
    assert_eq!(res[7], Ok("1000".to_string()), "composite extern argument must be a copy");
    assert_eq!(res[8], Err(()), "extern lookup must ignore Object.prototype");
    assert_eq!(res[9], Ok("22".to_string()), "tagged views keep working");
}

#[test]
fn js_non_numeric_unit_bases_fail_closed() {
    let body = "function f() returns Int\n  effects none\ndo\n  return 1\nend\n";
    for base in ["List<Int64>", "Own<Int64>", "Bytes"] {
        let m = unchecked(&format!("unit Bad: {base}\n{body}"));
        assert!(emit_err(&m, EmitTarget::Js).contains("Bad"), "unit over `{base}` must fail closed");
    }
    assert!(emit_err(&check_sal(BYTES_SAL), EmitTarget::Js).contains("Bytes"), "JS must reject Bytes");
}
