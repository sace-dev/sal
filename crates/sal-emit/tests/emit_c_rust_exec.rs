mod common;

use common::{TempDir, check_sal, emit_checked, find_rustc};
use sal_emit::emit::{CEmitOptions, emit_c_with_options};
use sal_emit::{EmitError, EmitTarget, emit_module};
use sal_core::parse_module;
use std::fs;
use std::process::Command;

fn run_c_cases(tag: &str, sal_src: &str, c_main: &str, ok_cases: &[&str], trap_cases: &[&str]) {
    let emitted = emit_checked(sal_src, EmitTarget::C);
    let dir = TempDir::new(&format!("emit_c_{tag}"));
    let src_path = dir.path().join("prog.c");
    let bin_path = dir.path().join("prog");
    let trap_hook = "\
#include <signal.h>\n\
static void __sal_on_trap(int sig) { _Exit(128 + sig); }\n\
__attribute__((constructor)) static void __sal_trap_ctor(void) {\n\
    signal(SIGILL, __sal_on_trap); signal(SIGABRT, __sal_on_trap); signal(SIGFPE, __sal_on_trap);\n\
}\n";
    fs::write(&src_path, format!("{emitted}\n{trap_hook}\n{c_main}\n")).expect("write C source");
    let cc = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"])
        .arg(&src_path).arg("-o").arg(&bin_path)
        .output().expect("spawn cc");
    assert!(cc.status.success(), "cc failed for {tag}:\n{emitted}\n{c_main}\nstderr:\n{}", String::from_utf8_lossy(&cc.stderr));
    for case in ok_cases {
        let out = Command::new(&bin_path).arg(case).output().expect("run C ok");
        assert!(out.status.success(), "C ok `{case}` failed: {:?}", out);
    }
    for case in trap_cases {
        let out = Command::new(&bin_path).arg(case).output().expect("run C trap");
        assert!(!out.status.success(), "C trap `{case}` should abort");
    }
}

fn run_rs_cases(tag: &str, sal_src: &str, rs_main: &str, ok_cases: &[&str], trap_cases: &[&str]) {
    let emitted = emit_checked(sal_src, EmitTarget::Rust);
    let dir = TempDir::new(&format!("emit_rs_{tag}"));
    let src_path = dir.path().join("prog.rs");
    let bin_path = dir.path().join("prog");
    fs::write(&src_path, format!("{emitted}\n{rs_main}\n")).expect("write Rust source");
    let rustc = find_rustc();
    let rc = Command::new(rustc)
        .args(["-O", "-D", "warnings"])
        .arg(&src_path).arg("-o").arg(&bin_path)
        .output().expect("spawn rustc");
    assert!(rc.status.success(), "rustc failed for {tag}:\n{emitted}\n{rs_main}\nstderr:\n{}", String::from_utf8_lossy(&rc.stderr));
    for case in ok_cases {
        let out = Command::new(&bin_path).arg(case).output().expect("run Rust ok");
        assert!(out.status.success(), "Rust ok `{case}` failed: {:?}", out);
    }
    for case in trap_cases {
        let out = Command::new(&bin_path).arg(case).output().expect("run Rust trap");
        assert!(!out.status.success(), "Rust trap `{case}` should panic");
    }
}

const ARITH_SAL: &str = "\
function u8Add(a: UInt8, b: UInt8) returns UInt8\n  effects none\ndo\n  return a + b\nend\n\
function u8Sub(a: UInt8, b: UInt8) returns UInt8\n  effects none\ndo\n  return a - b\nend\n\
function i8Div(a: Int8, b: Int8) returns Int8\n  effects none\ndo\n  return a / b\nend\n\
function i8Rem(a: Int8, b: Int8) returns Int8\n  effects none\ndo\n  return a % b\nend\n\
function i8Neg(a: Int8) returns Int8\n  effects none\ndo\n  return -a\nend\n\
function i64Mul(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a * b\nend\n\
function narrowI16ToI8(x: Int16) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n\
function castI8ToU16(x: Int8) returns UInt16\n  effects none\ndo\n  return x as UInt16\nend\n\
function floatToI8(x: Float64) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n\
function floatToI64(x: Float64) returns Int\n  effects none\ndo\n  return x as Int\nend\n";

const MATCH_NESTED_SAL: &str = "\
record A\n  v: Int\nend\n\
record B\n  a: A\n  w: Int\nend\n\
choice Mode\n  Idle\n  Active\nend\n\
choice Shape\n  Empty\n  Circle(r: Int)\n  Boxed(b: B)\nend\n\
function nestedBuildAndRead(x: Int, y: Int) returns Int\n  effects none\ndo\n\
  let a: A = A(v: x)\n  let b1: B = B(a: a, w: y)\n  let b2: B = B(a: a, w: y + 1)\n\
  return b1.a.v + b2.a.v + b1.w + b2.w\nend\n\
function matchIntAndBool(n: Int, flag: Bool) returns Int\n  effects none\ndo\n\
  let mut base: Int = 0\n  match flag\n    case true\n      base = 100\n    case false\n      base = 10\n  end\n\
  match n\n    case -1\n      return base - 1\n    case 0\n      return base\n\
    case 7\n      return base + 7\n    else\n      return base + n\n  end\nend\n\
function matchMode(m: Mode) returns Int\n  effects none\ndo\n\
  match m\n    case Idle\n      return 1\n    case Active\n      return 2\n  end\nend\n\
function evalShape(s: Shape) returns Int\n  effects none\ndo\n\
  match s\n    case Empty\n      return 0\n    case Circle(radius)\n      return radius * radius\n\
    case Boxed(inner)\n      return inner.a.v * 10 + inner.w\n  end\nend\n\
function buildAndEval(v: Int, w: Int) returns Int\n  effects none\ndo\n\
  let b: B = B(a: A(v: v), w: w)\n  let s1: Shape = Boxed(b: b)\n  let s2: Shape = Circle(r: 5)\n\
  let s3: Shape = Empty\n  return evalShape(s1) + evalShape(s2) + evalShape(s3)\nend\n";

const DECIMAL_SAL: &str = "\
unit Money: Decimal\n\
record Invoice\n  total: Money\nend\n\
function decimalExact() returns Bool\n  effects none\ndo\n\
  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  let neg: Decimal = -0.3\n  let sum: Decimal = a + b\n\
  return sum == 0.3 and (sum + neg) == 0.0 and a < b and b > a\nend\n\
function decimalFinancial() returns Int\n  effects none\ndo\n\
  let subtotal: Decimal = 19.99 * 3\n  let total: Decimal = subtotal + 0.03\n\
  let inv: Invoice = Invoice(total: total as Money)\n  let expected: Decimal = 60.00\n\
  let v: Decimal = inv.total as Decimal\n\
  if v == expected and decimalMantissa(v) == 60 and decimalScale(v) == 0\n    return v as Int\n  end\n\
  return -1\nend\n\
function decimalOverflow() returns Decimal\n  effects none\ndo\n\
  let big: Decimal = decimalFromScaled(999999999999999999, 0)\n  return big * big\nend\n\
function decimalScaleOverflow() returns Decimal\n  effects none\ndo\n\
  let tiny: Decimal = decimalFromScaled(1, 20)\n  return tiny * tiny\nend\n";

const OUT_OF_ORDER_SAL: &str = "\
function entry(x: Int) returns Int\n  effects none\ndo\n\
  let leaf: A = A(v: x)\n  let b: B = B(a: leaf, dist: (x + 2) as Meter)\n\
  let wrap: Outer = Outer(shape: Boxed(b: b), tag: Weight(m: (x * 3) as Meter))\n\
  return scoreOuter(wrap)\nend\n\
function scoreOuter(o: Outer) returns Int\n  effects none\ndo\n\
  let mut acc: Int = 0\n  match o.shape\n    case Empty\n      acc = 0\n\
    case Boxed(inner)\n      acc = inner.a.v * 10 + (inner.dist as Int)\n\
    case Weight(m)\n      acc = m as Int\n  end\n\
  match o.tag\n    case Weight(m)\n      return acc + (m as Int)\n    else\n      return acc\n  end\nend\n\
record Outer\n  shape: Shape\n  tag: Shape\nend\n\
choice Shape\n  Empty\n  Boxed(b: B)\n  Weight(m: Meter)\nend\n\
record B\n  a: A\n  dist: Meter\nend\n\
record A\n  v: Int\nend\n\
unit Meter: Int\n";

const CONTRACTS_SAL: &str = "\
record Counter\n  val: Int\nend\n\
function requirePos(v: Int) returns Int\n  effects none\n  requires v > 0\ndo\n  return v\nend\n\
function checkNonNeg(x: Int, early: Bool) returns Int\n  effects none\n  ensures result >= 0\ndo\n  if early\n    return x\n  end\n  return x - 10\nend\n\
function bumpScalar(edit x: Int, delta: Int, early: Bool) returns Unit\n  effects none\n  ensures x > old(x)\ndo\n  if early\n    x = x + delta\n    return\n  end\n  x = x + delta\nend\n\
function bumpCounter(edit c: Counter, delta: Int, buggy: Bool) returns Int\n  effects none\n  ensures c.val == old(c.val) + delta\n  ensures c.val >= old(c).val\n  ensures result == c.val\ndo\n  if not buggy\n    c.val = c.val + delta\n  end\n  return c.val\nend\n";

#[test]
fn checked_arithmetic_and_casts_trap_in_c11_and_rust() {
    let c_main = r#"
#include <string.h>
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const char *k = argv[1];
    if (strcmp(k, "ok") == 0) {
        if (u8Add(200, 55) != 255 || u8Sub(255, 255) != 0) return 10;
        if (i8Div(-128, 2) != -64 || i8Rem(-127, 10) != -7 || i8Neg(-127) != 127) return 11;
        if (i64Mul(1000000LL, 1000000LL) != 1000000000000LL) return 12;
        if (narrowI16ToI8(127) != 127 || narrowI16ToI8(-128) != -128) return 13;
        if (castI8ToU16(127) != 127 || floatToI8(-128.9) != -128 || floatToI64(42.75) != 42) return 14;
        return 0;
    }
    if (strcmp(k, "u8_ov") == 0) return (int)u8Add(255, 1);
    if (strcmp(k, "u8_uf") == 0) return (int)u8Sub(0, 1);
    if (strcmp(k, "i8_div_min") == 0) return (int)i8Div(-128, -1);
    if (strcmp(k, "i8_rem_min") == 0) return (int)i8Rem(-128, -1);
    if (strcmp(k, "i8_neg_min") == 0) return (int)i8Neg(-128);
    if (strcmp(k, "i64_mul_ov") == 0) return (int)i64Mul(1LL << 40, 1LL << 40);
    if (strcmp(k, "narrow_ov") == 0) return (int)narrowI16ToI8(128);
    if (strcmp(k, "neg_to_u16") == 0) return (int)castI8ToU16(-1);
    if (strcmp(k, "f_ov") == 0) return (int)floatToI8(128.0);
    if (strcmp(k, "f_nan") == 0) { volatile double z = 0.0; return (int)floatToI64(z / z); }
    if (strcmp(k, "f_inf") == 0) { volatile double o = 1.0, z = 0.0; return (int)floatToI64(o / z); }
    return 3;
}"#;
    let rs_main = r#"
fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("ok") => {
            assert_eq!(u8Add(200, 55), 255); assert_eq!(u8Sub(255, 255), 0);
            assert_eq!(i8Div(-128, 2), -64); assert_eq!(i8Rem(-127, 10), -7); assert_eq!(i8Neg(-127), 127);
            assert_eq!(i64Mul(1_000_000, 1_000_000), 1_000_000_000_000);
            assert_eq!(narrowI16ToI8(127), 127); assert_eq!(narrowI16ToI8(-128), -128);
            assert_eq!(castI8ToU16(127), 127); assert_eq!(floatToI8(-128.9), -128); assert_eq!(floatToI64(42.75), 42);
        }
        Some("u8_ov") => { let _ = u8Add(255, 1); }
        Some("u8_uf") => { let _ = u8Sub(0, 1); }
        Some("i8_div_min") => { let _ = i8Div(-128, -1); }
        Some("i8_rem_min") => { let _ = i8Rem(-128, -1); }
        Some("i8_neg_min") => { let _ = i8Neg(-128); }
        Some("i64_mul_ov") => { let _ = i64Mul(1_i64 << 40, 1_i64 << 40); }
        Some("narrow_ov") => { let _ = narrowI16ToI8(128); }
        Some("neg_to_u16") => { let _ = castI8ToU16(-1); }
        Some("f_ov") => { let _ = floatToI8(128.0); }
        Some("f_nan") => { let _ = floatToI64(f64::NAN); }
        Some("f_inf") => { let _ = floatToI64(f64::INFINITY); }
        _ => std::process::exit(3),
    }
}"#;
    let traps = [
        "u8_ov", "u8_uf", "i8_div_min", "i8_rem_min", "i8_neg_min", "i64_mul_ov",
        "narrow_ov", "neg_to_u16", "f_ov", "f_nan", "f_inf",
    ];
    run_c_cases("arith", ARITH_SAL, c_main, &["ok"], &traps);
    run_rs_cases("arith", ARITH_SAL, rs_main, &["ok"], &traps);
}

#[test]
fn match_and_nested_records_and_choices_execute_in_c11_and_rust() {
    let c_main = r#"
int main(void) {
    if (nestedBuildAndRead(1, 2) != 7) return 1;
    if (matchIntAndBool(-1, true) != 99 || matchIntAndBool(7, false) != 17) return 2;
    if (matchIntAndBool(5, true) != 105) return 3;
    if (matchMode(Mode_Idle) != 1 || matchMode(Mode_Active) != 2) return 4;
    if (buildAndEval(1, 2) != 37) return 5;
    return 0;
}"#;
    let rs_main = r#"
fn main() {
    assert_eq!(nestedBuildAndRead(1, 2), 7); assert_eq!(matchIntAndBool(-1, true), 99);
    assert_eq!(matchIntAndBool(7, false), 17); assert_eq!(matchIntAndBool(5, true), 105);
    assert_eq!(matchMode(Mode::Idle), 1); assert_eq!(matchMode(Mode::Active), 2);
    assert_eq!(buildAndEval(1, 2), 37);
}"#;
    run_c_cases("match_nested", MATCH_NESTED_SAL, c_main, &["ok"], &[]);
    run_rs_cases("match_nested", MATCH_NESTED_SAL, rs_main, &["ok"], &[]);
}

#[test]
fn decimal128_exact_and_overflow_trap_in_c11_and_rust() {
    let c_main = r#"
#include <string.h>
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "ok") == 0) { if (!decimalExact() || decimalFinancial() != 60) return 10; return 0; }
    if (strcmp(argv[1], "ov") == 0) { (void)decimalOverflow(); return 0; }
    if (strcmp(argv[1], "scale_ov") == 0) { (void)decimalScaleOverflow(); return 0; }
    return 3;
}"#;
    let rs_main = r#"
fn main() {
    let args: Vec<String> = std::env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("ok") => { assert!(decimalExact()); assert_eq!(decimalFinancial(), 60); }
        Some("ov") => { let _ = decimalOverflow(); }
        Some("scale_ov") => { let _ = decimalScaleOverflow(); }
        _ => std::process::exit(3),
    }
}"#;
    run_c_cases("dec", DECIMAL_SAL, c_main, &["ok"], &["ov", "scale_ov"]);
    run_rs_cases("dec", DECIMAL_SAL, rs_main, &["ok"], &["ov", "scale_ov"]);
}

#[test]
fn out_of_order_nested_record_choice_and_unit_compile_and_execute_in_c11() {
    let c_main = "int main(void) { if (entry(3) != 44) return 1; if (entry(0) != 2) return 2; return 0; }";
    run_c_cases("out_of_order", OUT_OF_ORDER_SAL, c_main, &["ok"], &[]);
    let cyclic_rec = parse_module("record A\n  b: B\nend\nrecord B\n  a: A\nend\n").expect("parse cyclic rec");
    assert_eq!(emit_module(&cyclic_rec, EmitTarget::C), Err(EmitError::Unsupported { target: "c", construct: "cyclic type".to_string() }));
    let cyclic_choice = parse_module("choice Tree\n  Leaf\n  Branch(next: Tree)\nend\n").expect("parse cyclic choice");
    assert_eq!(emit_module(&cyclic_choice, EmitTarget::C), Err(EmitError::Unsupported { target: "c", construct: "cyclic type".to_string() }));
}

#[test]
fn ast_fuzzer_regressions_match_variant_edit_record_and_self_cmp_in_c11_and_rust() {
    let sal = "\
record Rec0\n  f0: Int\nend\nchoice Ch0\n  C0V0\n  C0V1(p0: Int)\nend\n\
function reset(edit r: Rec0) returns Unit\n  effects none\ndo\n  r = Rec0(f0: 42)\nend\n\
function runAll(x: Int) returns Int\n  effects none\ndo\n\
  let mut r = Rec0(f0: x)\n  reset(edit r)\n  let mut acc: Int = r.f0\n  acc = acc\n\
  if x > x\n    acc = acc + 100\n  end\n  if x == x\n    acc = acc + 1\n  end\n\
  match C0V1(p0: 7)\n    case C0V0\n      acc = acc + 200\n    case C0V1(v)\n      acc = acc + v\n  end\n\
  return acc\nend\n";
    let c_main = "int main(void) { if (runAll(9) != 50) return 1; if (runAll(0) != 50) return 2; return 0; }";
    let rs_main = "fn main() { assert_eq!(runAll(9), 50); assert_eq!(runAll(0), 50); }";
    run_c_cases("ast_reg", sal, c_main, &["ok"], &[]);
    run_rs_cases("ast_reg", sal, rs_main, &["ok"], &[]);
}

#[test]
fn c11_choice_match_dead_branch_compiles_cleanly_under_gcc_werror() {
    let sal = "\
record Rec0\n  a: Int\n  b: Int\nend\nchoice C1\n  C1V0\n  C1V1(p0: Rec0)\n  C1V2(p0: Int, p1: Int)\nend\n\
function matchFreshChoice(x: Int, y: Int, sel: Int) returns Int\n  effects none\ndo\n\
  let mut acc: Int = 0\n\
  match C1V1(p0: Rec0(a: x, b: y))\n    case C1V0\n      acc = acc + 1\n    case C1V1(r)\n      acc = acc + r.a + r.b\n    case C1V2(p0, p1)\n      acc = acc + p0 + p1\n  end\n\
  let mut v: C1 = C1V0\n  if sel == 1\n    v = C1V1(p0: Rec0(a: x, b: y))\n  else if sel != 0\n    v = C1V2(p0: x, p1: y)\n  end\n\
  match v\n    case C1V0\n      return acc + 10\n    case C1V1(r)\n      return acc + r.a * 2 + r.b\n    case C1V2(p0, p1)\n      return acc + p0 - p1\n  end\nend\n";
    let c_main = "int main(void) { if (matchFreshChoice(3, 5, 0) != 18) return 1; if (matchFreshChoice(3, 5, 1) != 19) return 2; if (matchFreshChoice(3, 5, 2) != 6) return 3; return 0; }";
    run_c_cases("gcc_maybe_uninit_choice", sal, c_main, &["ok"], &[]);
    let rs_code = emit_module(&check_sal(sal), EmitTarget::Rust).expect("emit rust shorthand");
    assert!(rs_code.contains("C1::C1V2 { p0, p1 }"), "Rust must use shorthand pattern:\n{rs_code}");
    assert!(!rs_code.contains("p0: p0"), "Rust emitted non_shorthand_field_patterns:\n{rs_code}");
    let rs_main = "fn main() { assert_eq!(matchFreshChoice(3, 5, 0), 18); assert_eq!(matchFreshChoice(3, 5, 1), 19); assert_eq!(matchFreshChoice(3, 5, 2), 6); }";
    run_rs_cases("rust_shorthand_patterns", sal, rs_main, &["ok"], &[]);
}

#[test]
fn c11_parens_builtin_overflow_header_and_fault_flag() {
    let sal = "\
record Pair\n  a: Int\n  b: Int\nend\n\
function eqLoop(p: Pair) returns Int\n  effects none\ndo\n  let mut x: Int = p.a\n  if x == p.b\n    return x + 1\n  end\n  while x == p.a\n    x = x + 2\n  end\n  return x\nend\n\
function mathOps(a: Int, b: Int) returns Int\n  effects none\ndo\n  let s: Int = a + b\n  let d: Int = s - b\n  let m: Int = d * 2\n  return m / b\nend\n\
function narrow(x: Int) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n";
    let module = check_sal(sal);
    let c_default = emit_module(&module, EmitTarget::C).expect("emit C default");
    assert!(c_default.contains("if (x == p->b)"), "must strip outer parens in if:\n{c_default}");
    assert!(!c_default.contains("if ((x == p->b))"), "must not emit -Wparentheses-equality:\n{c_default}");
    assert!(c_default.contains("while (x == p->a)"), "must strip outer parens in while:\n{c_default}");
    assert!(!c_default.contains("while ((x == p->a))"), "must not emit double parens in while:\n{c_default}");
    assert!(c_default.contains("__builtin_add_overflow"), "missing builtin add:\n{c_default}");
    assert!(c_default.contains("__builtin_sub_overflow"), "missing builtin sub:\n{c_default}");
    assert!(c_default.contains("__builtin_mul_overflow"), "missing builtin mul:\n{c_default}");
    assert!(c_default.contains("abort();"), "default must keep abort():\n{c_default}");
    let hdr = emit_c_with_options(&module, CEmitOptions { emit_header: true, fault_flag: true }).expect("emit .h");
    assert!(hdr.contains("#pragma once") && hdr.contains("extern int sal_fault;"), "{hdr}");
    assert!(hdr.contains("int64_t eqLoop(const Pair *restrict p);") && !hdr.contains("sal_add_i64"), "{hdr}");
    let c_flag = emit_c_with_options(&module, CEmitOptions { emit_header: false, fault_flag: true }).expect("emit flag C");
    assert!(c_flag.contains("int sal_fault = 0;") && !c_flag.contains("abort()"), "{c_flag}");
    let dir = TempDir::new("c11_hdr_flag");
    let (h_p, c_p, m_p, bin) = (dir.path().join("m.h"), dir.path().join("m.c"), dir.path().join("main.c"), dir.path().join("prog"));
    fs::write(&h_p, &hdr).expect("write h");
    fs::write(&c_p, &c_flag).expect("write c");
    fs::write(&m_p, r#"#include "m.h"
int main(void) {
    Pair p = { 3, 3 }; if (eqLoop(&p) != 4 || sal_fault != 0) return 1;
    Pair q = { 3, 5 }; if (eqLoop(&q) != 5 || sal_fault != 0) return 2;
    if (mathOps(10, 2) != 10 || sal_fault != 0) return 3;
    (void)mathOps(INT64_MAX, 1); if (sal_fault != 1 || sal_fault_code != 1) return 4;
    sal_fault = 0; sal_fault_code = 0; (void)mathOps(10, 0); if (sal_fault != 1 || sal_fault_code != 2) return 5;
    sal_fault = 0; sal_fault_code = 0; (void)narrow(200); if (sal_fault != 1 || sal_fault_code != 3) return 6;
    return 0;
}"#).expect("write main");
    let cc = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]).arg(&c_p).arg(&m_p).arg("-o").arg(&bin).output().expect("cc");
    assert!(cc.status.success(), "2-TU cc failed:\n{}", String::from_utf8_lossy(&cc.stderr));
    let run = Command::new(&bin).output().expect("run");
    assert!(run.status.success(), "2-TU fault-flag run failed: {run:?}");
}

#[test]
fn contracts_requires_ensures_and_old_enforced_in_c11_and_rust() {
    let req_only = check_sal("function requirePosOnly(v: Int) returns Int\n  effects none\n  requires v > 0\ndo\n  return v\nend\n");
    let c_req = emit_module(&req_only, EmitTarget::C).expect("emit C req_only");
    assert!(c_req.contains("#include <stdlib.h>") && c_req.contains("abort();"), "missing stdlib/abort:\n{c_req}");
    let c_req_flag = emit_c_with_options(&req_only, CEmitOptions { emit_header: false, fault_flag: true }).expect("emit C req_only flag");
    assert!(c_req_flag.contains("int sal_fault = 0;") && c_req_flag.contains("sal_fault_code = 4;") && !c_req_flag.contains("abort()"), "{c_req_flag}");

    let c_main = r#"
#include <string.h>
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *c = argv[1];
    if (strcmp(c, "req_ok") == 0) return requirePos(5) == 5 ? 0 : 1;
    if (strcmp(c, "req_zero") == 0) { (void)requirePos(0); return 0; }
    if (strcmp(c, "ens_early_ok") == 0) return checkNonNeg(5, true) == 5 ? 0 : 1;
    if (strcmp(c, "ens_early_bad") == 0) { (void)checkNonNeg(-1, true); return 0; }
    if (strcmp(c, "ens_late_ok") == 0) return checkNonNeg(12, false) == 2 ? 0 : 1;
    if (strcmp(c, "ens_late_bad") == 0) { (void)checkNonNeg(5, false); return 0; }
    if (strcmp(c, "old_scalar_ok") == 0) { int64_t x = 10, y = 10; bumpScalar(&x, 3, false); bumpScalar(&y, 2, true); return (x == 13 && y == 12) ? 0 : 1; }
    if (strcmp(c, "old_scalar_bad") == 0) { int64_t x = 10; bumpScalar(&x, 0, false); return 0; }
    if (strcmp(c, "old_scalar_early_bad") == 0) { int64_t x = 10; bumpScalar(&x, -1, true); return 0; }
    if (strcmp(c, "old_rec_ok") == 0) { Counter ctr = { .val = 7 }; return (bumpCounter(&ctr, 3, false) == 10 && ctr.val == 10) ? 0 : 1; }
    if (strcmp(c, "old_rec_bad_field") == 0) { Counter ctr = { .val = 7 }; (void)bumpCounter(&ctr, 3, true); return 0; }
    if (strcmp(c, "old_rec_bad_whole") == 0) { Counter ctr = { .val = 7 }; (void)bumpCounter(&ctr, -2, false); return 0; }
    return 2;
}"#;
    let ok = ["req_ok", "ens_early_ok", "ens_late_ok", "old_scalar_ok", "old_rec_ok"];
    let traps = ["req_zero", "ens_early_bad", "ens_late_bad", "old_scalar_bad", "old_scalar_early_bad", "old_rec_bad_field", "old_rec_bad_whole"];
    run_c_cases("contracts_abort", CONTRACTS_SAL, c_main, &ok, &traps);

    let c_flag = emit_c_with_options(&check_sal(CONTRACTS_SAL), CEmitOptions { emit_header: false, fault_flag: true }).expect("emit C flag");
    let dir = TempDir::new("emit_c_contracts_flag");
    let (src_p, bin_p) = (dir.path().join("prog.c"), dir.path().join("prog"));
    let flag_main = r#"
int main(void) {
    if (requirePos(5) != 5 || sal_fault != 0) return 1;
    (void)requirePos(0); if (sal_fault != 1 || sal_fault_code != 4) return 2;
    sal_fault = 0; sal_fault_code = 0; if (checkNonNeg(5, true) != 5 || sal_fault != 0) return 3;
    (void)checkNonNeg(-1, true); if (sal_fault != 1 || sal_fault_code != 4) return 4;
    sal_fault = 0; sal_fault_code = 0; if (checkNonNeg(12, false) != 2 || sal_fault != 0) return 5;
    (void)checkNonNeg(5, false); if (sal_fault != 1 || sal_fault_code != 4) return 6;
    sal_fault = 0; sal_fault_code = 0; int64_t x = 10; bumpScalar(&x, 3, false); if (x != 13 || sal_fault != 0) return 7;
    bumpScalar(&x, 0, false); if (sal_fault != 1 || sal_fault_code != 4) return 8;
    sal_fault = 0; sal_fault_code = 0; bumpScalar(&x, -1, true); if (sal_fault != 1 || sal_fault_code != 4) return 9;
    sal_fault = 0; sal_fault_code = 0; Counter ctr = { .val = 7 };
    if (bumpCounter(&ctr, 3, false) != 10 || ctr.val != 10 || sal_fault != 0) return 10;
    (void)bumpCounter(&ctr, 3, true); if (sal_fault != 1 || sal_fault_code != 4) return 11;
    sal_fault = 0; sal_fault_code = 0; (void)bumpCounter(&ctr, -2, false); if (sal_fault != 1 || sal_fault_code != 4) return 12;
    return 0;
}"#;
    fs::write(&src_p, format!("{c_flag}\n{flag_main}\n")).expect("write C flag source");
    let compiler = if Command::new("clang").arg("--version").output().is_ok() { "clang" } else { "cc" };
    let cc = Command::new(compiler).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]).arg(&src_p).arg("-o").arg(&bin_p).output().expect("spawn C compiler");
    assert!(cc.status.success(), "{compiler} flag failed:\n{c_flag}\nstderr:\n{}", String::from_utf8_lossy(&cc.stderr));
    assert!(Command::new(&bin_p).output().expect("run C flag").status.success(), "C fault-flag contracts run failed");

    let rs_main = r#"
fn main() {
    match std::env::args().nth(1).unwrap_or_default().as_str() {
        "req_ok" => assert_eq!(requirePos(5), 5),
        "req_zero" => { let _ = requirePos(0); }
        "ens_early_ok" => assert_eq!(checkNonNeg(5, true), 5),
        "ens_early_bad" => { let _ = checkNonNeg(-1, true); }
        "ens_late_ok" => assert_eq!(checkNonNeg(12, false), 2),
        "ens_late_bad" => { let _ = checkNonNeg(5, false); }
        "old_scalar_ok" => { let (mut x, mut y) = (10_i64, 10_i64); bumpScalar(&mut x, 3, false); bumpScalar(&mut y, 2, true); assert_eq!((x, y), (13, 12)); }
        "old_scalar_bad" => { let mut x = 10_i64; bumpScalar(&mut x, 0, false); }
        "old_scalar_early_bad" => { let mut x = 10_i64; bumpScalar(&mut x, -1, true); }
        "old_rec_ok" => { let mut ctr = Counter { val: 7 }; assert_eq!(bumpCounter(&mut ctr, 3, false), 10); assert_eq!(ctr.val, 10); }
        "old_rec_bad_field" => { let mut ctr = Counter { val: 7 }; let _ = bumpCounter(&mut ctr, 3, true); }
        "old_rec_bad_whole" => { let mut ctr = Counter { val: 7 }; let _ = bumpCounter(&mut ctr, -2, false); }
        _ => std::process::exit(3),
    }
}"#;
    run_rs_cases("contracts", CONTRACTS_SAL, rs_main, &ok, &traps);
}

#[test]
fn contracts_hygiene_and_unit_return_in_c11_and_rust() {
    let sal = "\
record HBox\n  v: Int\nend\n\
function bypassRes(sal_res: Int, bad: Bool) returns Int\n  effects none\n  ensures result == sal_res\ndo\n  if bad\n    return sal_res + 1\n  end\n  return sal_res\nend\n\
function bypassOld(edit b: HBox, bad: Bool) returns Int\n  effects none\n  ensures b.v == old(b.v) + 1\ndo\n  let sal_old_0: Int = 999\n  if bad\n    b.v = sal_old_0 + 1\n    return b.v\n  end\n  b.v = b.v + 1\n  return b.v + sal_old_0 - sal_old_0\nend\n\
function bypassParam(x: Int) returns Int\n  effects none\n  ensures result > x\ndo\n  if true\n    let x: Int = -1000\n    return x + 1000\n  end\n  return x + 1\nend\n\
function unitRetUnit(edit b: HBox, bad: Bool) returns Unit\n  effects none\n  ensures b.v > old(b.v)\ndo\n  if bad\n    return Unit\n  end\n  b.v = b.v + 1\n  return Unit\nend\n";
    let c_main = r#"
#include <string.h>
int main(int argc, char **argv) {
    if (argc < 2) return 1;
    const char *c = argv[1]; HBox b = { .v = 10 };
    if (strcmp(c, "ok") == 0) { unitRetUnit(&b, false); return (bypassRes(7, false) == 7 && bypassOld(&b, false) == 12 && bypassParam(-5) == 0) ? 0 : 1; }
    if (strcmp(c, "res") == 0) { (void)bypassRes(7, true); return 0; }
    if (strcmp(c, "old") == 0) { (void)bypassOld(&b, true); return 0; }
    if (strcmp(c, "param") == 0) { (void)bypassParam(5); return 0; }
    if (strcmp(c, "unit") == 0) { unitRetUnit(&b, true); return 0; }
    return 2;
}"#;
    let rs_main = r#"
fn main() {
    let mut b = HBox { v: 10 };
    match std::env::args().nth(1).unwrap_or_default().as_str() {
        "ok" => { unitRetUnit(&mut b, false); assert_eq!((bypassRes(7, false), bypassOld(&mut b, false), bypassParam(-5)), (7, 12, 0)); }
        "res" => { let _ = bypassRes(7, true); }
        "old" => { let _ = bypassOld(&mut b, true); }
        "param" => { let _ = bypassParam(5); }
        "unit" => { unitRetUnit(&mut b, true); }
        _ => std::process::exit(3),
    }
}"#;
    run_c_cases("hygiene_c", sal, c_main, &["ok"], &["res", "old", "param", "unit"]);
    run_rs_cases("hygiene_rs", sal, rs_main, &["ok"], &["res", "old", "param", "unit"]);
}
