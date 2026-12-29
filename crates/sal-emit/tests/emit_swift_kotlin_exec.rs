mod common;

use common::{TempDir, assert_emit_unsupported, check_sal};
use sal_emit::{EmitTarget, emit_module};
use sal_core::ast::{
    CallArg, Expr, FnDecl, FnSig, Item, Module, Param, ParamMode, Span, Stmt, TypeExpr,
};
use sal_core::{check_module, parse_module};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn compile_swift(tag: &str, sal_src: &str, driver_swift: &str) -> (TempDir, PathBuf) {
    let swiftc = common::find_swiftc().expect("swiftc must be installed to execute Swift tests");
    let module = check_sal(sal_src);
    let emitted = emit_module(&module, EmitTarget::Swift).unwrap_or_else(|e| panic!("{tag} emit swift failed: {e}"));
    let full_src = format!("{emitted}\n// --- Driver ---\n{driver_swift}\n");
    let dir = TempDir::new(&format!("emit_sk_{tag}"));
    let (src_path, bin_path) = (dir.path().join("main.swift"), dir.path().join("main_bin"));
    fs::write(&src_path, &full_src).expect("write swift source");
    let compile = Command::new(&swiftc).args(["-O"]).arg(&src_path).arg("-o").arg(&bin_path).output().expect("spawn swiftc");
    assert!(compile.status.success(), "{tag}: swiftc failed:\n{full_src}\n--- STDERR ---\n{}", String::from_utf8_lossy(&compile.stderr));
    (dir, bin_path)
}

fn assert_swift_ok(tag: &str, sal_src: &str, driver_swift: &str, expected: &str) {
    let (_dir, bin_path) = compile_swift(tag, sal_src, driver_swift);
    let out = Command::new(&bin_path).output().expect("run swift binary");
    assert!(
        out.status.success(),
        "{tag}: failed ({:?}):\nstdout: {}\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expected);
}

fn run_swift_bin(tag: &str, sal_src: &str, driver_swift: &str, ok_case: (&str, &str), trap_cases: &[&str]) {
    let (_dir, bin_path) = compile_swift(tag, sal_src, driver_swift);
    let ok = Command::new(&bin_path).arg(ok_case.0).output().expect("run swift ok");
    assert!(ok.status.success(), "{tag} `{}` failed: {}", ok_case.0, String::from_utf8_lossy(&ok.stderr));
    assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), ok_case.1, "{tag} stdout mismatch");
    for tc in trap_cases {
        let out = Command::new(&bin_path).arg(tc).output().expect("run swift trap");
        assert!(!out.status.success(), "{tag} `{tc}` should trap, got `{}`", String::from_utf8_lossy(&out.stdout));
    }
}

#[test]
fn swift_executes_match_nested_records_choices_and_edit_inout() {
    let sal = "\
unit Score: Int\n\
record Point\n  x: Int\n  y: Int\nend\n\
choice Shape\n  Dot\n  Rect(w: Int, h: Int)\n  Shifted(origin: Point, pad: Int)\nend\n\
record Canvas\n  origin: Point\n  active: Shape\nend\n\
function areaOf(s: Shape) returns Int\n  effects none\ndo\n\
  match s\n    case Dot\n      return 1\n    case Rect(w, h)\n      return w * h\n    case Shifted(pt, pad)\n      return pt.x + pt.y + pad\n  end\n  return 0\nend\n\
function classify(n: Int, flag: Bool) returns Int\n  effects none\ndo\n\
  var bonus: Int = 0\n  match flag\n    case true\n      bonus = 10\n    case false\n      bonus = 20\n  end\n\
  match n\n    case 0\n      return bonus\n    case 1\n      return bonus + 1\n    else\n      return bonus + n * 2\n  end\nend\n\
function bumpScalar(edit v: Int, delta: Int) returns Unit\n  effects none\ndo\n  v = v + delta\nend\n\
function mutateNested(edit c: Canvas, dx: Int) returns Int\n  effects none\ndo\n  c.origin.x = c.origin.x + dx\n  return areaOf(c.active) + c.origin.x\nend\n\
function valueSemanticsCheck() returns Int\n  effects none\ndo\n\
  var a = Canvas(origin: Point(x: 3, y: 4), active: Rect(w: 5, h: 6))\n  var b = a\n  b.origin.x = 99\n\
  let r1 = mutateNested(edit a, 7)\n  var counter: Int = 5\n  bumpScalar(edit counter, 8)\n  return r1 + a.origin.x + b.origin.x + counter\nend\n";
    let driver = r#"
let v1 = valueSemanticsCheck()
let v2 = classify(0, true) + classify(1, false) + classify(4, true)
let v3 = areaOf(Shape.Dot) + areaOf(Shape.Shifted(origin: Point(x: 2, y: 3), pad: 4))
print("\(v1),\(v2),\(v3)")
"#;
    assert_swift_ok("match_nested_edit", sal, driver, "162,49,10");
}

#[test]
fn swift_executes_bank_example_and_exact_decimal() {
    let bank_sal = include_str!("../../../examples/bank.sal");
    assert_swift_ok(
        "bank_example",
        bank_sal,
        r#"print("\(transferDemo(100, 35)),\(transferDemo(10, 50)),\(fibonacci(10))")"#,
        "35,-2,55",
    );
    let dec_sal = "\
unit Money: Decimal\n\
record Invoice\n  subtotal: Money\n  tax: Money\nend\n\
function decimalSuite() returns Int\n  effects none\ndo\n\
  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  let neg: Decimal = -0.3\n  let sum: Decimal = a + b\n\
  if not (sum == 0.3 and (sum + neg) == 0.0)\n    return -10\n  end\n\
  let inv = Invoice(subtotal: (19.99 * 3) Money, tax: 0.03 Money)\n\
  let total: Decimal = (inv.subtotal as Decimal) + (inv.tax as Decimal)\n  let expected: Decimal = 60.00\n\
  let s1 = decimalFromScaled(10, 1)\n  let s2 = decimalFromScaled(100, 2)\n\
  let s3 = decimalMul(decimalSub(decimalAdd(s1, decimalFromInt(2)), decimalFromScaled(5, 1)), decimalFromInt(4))\n\
  if total == expected and decimalMantissa(total) == 60 and decimalScale(total) == 0 and decimalEquals(s1, s2) and decimalLessThan(s1, s3) and s3 == 10.0\n\
    return (total as Int) + decimalMantissa(s3)\n  end\n  return -1\nend\n";
    assert_swift_ok("exact_decimal", dec_sal, "print(decimalSuite())", "70");
}

#[test]
fn swift_checked_overflow_divzero_narrowing_and_decimal_bounds_trap() {
    let trap_sal = "\
function addI8(a: Int8, b: Int8) returns Int8\n  effects none\ndo\n  return a + b\nend\n\
function subU8(a: UInt8, b: UInt8) returns UInt8\n  effects none\ndo\n  return a - b\nend\n\
function divI64(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a / b\nend\n\
function narrowToI8(x: Int) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n\
function floatToI8(x: Float) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n\
function decAdd(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a + b\nend\n\
function decMul(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a * b\nend\n";
    let driver = r#"
switch CommandLine.arguments[1] {
case "ok": print("\(addI8(100, 27)),\(narrowToI8(-128)),\(floatToI8(3.9)),\(floatToI8(-12.7))")
case "trap_i8_add": print(addI8(127, 1))
case "trap_u8_sub": print(subU8(0, 1))
case "trap_div_zero": print(divI64(10, 0))
case "trap_min_div_neg1": print(divI64(Int64.min, -1))
case "trap_narrow_i8": print(narrowToI8(200))
case "trap_float_nan": print(floatToI8(Double.nan))
case "trap_float_oor": print(floatToI8(200.0))
case "trap_dec_ov": print(decAdd(Decimal(string: "9999999999999999999999999999999999")!, Decimal(1)))
case "trap_dec_scale": print(decMul(Decimal(string: "0.0000000000000000000000000001")!, Decimal(string: "0.1")!))
default: fatalError("unknown case")
}
"#;
    run_swift_bin(
        "checked_traps",
        trap_sal,
        driver,
        ("ok", "127,-128,3,-12"),
        &[
            "trap_i8_add", "trap_u8_sub", "trap_div_zero", "trap_min_div_neg1",
            "trap_narrow_i8", "trap_float_nan", "trap_float_oor", "trap_dec_ov", "trap_dec_scale",
        ],
    );
}

#[test]
fn kotlin_emits_checked_executable_code_for_records_choices_match_and_decimal() {
    let sal = "\
unit Money: Decimal\n\
record Inner\n  count: UInt8\nend\n\
record Envelope\n  inner: Inner\n  amount: Money\nend\n\
choice Action\n  Noop\n  Deposit(target: Inner, delta: Int)\nend\n\
function runCase(edit env: Envelope, act: Action, x: Int) returns Int\n  effects none\ndo\n\
  var total: Int = x + 1\n  let copyEnv = env\n  let narrowed: Int8 = x as Int8\n  var i: Int = 0\n\
  while i < 3\n    total = total + (narrowed as Int)\n    i = i + 1\n  end\n\
  if env.amount == 0.3 Money\n    env.inner.count = env.inner.count + 1\n  else if env.amount > 0.3 Money\n    total = total - 1\n  else\n    total = total + 2\n  end\n\
  match act\n    case Noop\n      return total + (copyEnv.inner.count as Int)\n    case Deposit(t, d)\n      return total + (t.count as Int) + d\n  end\nend\n\
function decimalCheck() returns Bool\n  effects none\ndo\n  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  return (a + b) == 0.3\nend\n\
function decToInt(d: Decimal) returns Int\n  effects none\ndo\n  return d as Int\nend\n";
    let module = check_sal(sal);
    let kt = emit_module(&module, EmitTarget::Kotlin).expect("emit kotlin");
    for needle in [
        "import java.math.BigDecimal",
        "typealias Money = BigDecimal",
        "data class Envelope(",
        "fun deepCopy(): Envelope = copy(inner = inner.deepCopy())",
        "sealed class Action {",
        "data object Noop : Action()",
        "data class Deposit(val target: Inner, val delta: Long) : Action()",
        "private fun salAddI64(a: Long, b: Long): Long = Math.addExact(a, b)",
        "private fun salAddU8(a: UByte, b: UByte): UByte",
        "private fun salDivI64(a: Long, b: Long): Long",
        "private fun salCheckDec(v: BigDecimal): BigDecimal",
        "val copyEnv: Envelope = (env).deepCopy()",
        "salCheckSigned((x).toLong(), -128L, 127L).toByte()",
        "salAddU8(env.inner.count, (1u).toUByte())",
        "when (__sal_m0) {",
        "is Action.Noop -> {",
        "is Action.Deposit -> {",
        "val t: Inner = __sal_m0.target.deepCopy()",
        "val d: Long = __sal_m0.delta",
        "((salDecAdd(a, b)).compareTo(salDecLit(\"0.3\")) == 0)",
        "salDecToSigned((d), Long.MIN_VALUE, 9223372036854775807L).toLong()",
    ] {
        assert!(kt.contains(needle), "Kotlin output missing `{needle}`:\n{kt}");
    }
    assert!(!kt.contains("-9223372036854775808L"), "Kotlin emitted out-of-range Long min:\n{kt}");

    let bank = parse_module(include_str!("../../../examples/bank.sal")).expect("parse bank");
    let bank_kt = emit_module(&bank, EmitTarget::Kotlin).expect("emit bank kotlin");
    assert!(bank_kt.contains("typealias Cents = Long"));
    assert!(bank_kt.contains("fun applyTransfer(from: Account, to: Account, amount: Long): Long"));
    assert!(bank_kt.contains("salSubI64(from.balance, amount)"));
    assert!(bank_kt.contains("salAddI64(to.balance, amount)"));

    let kw_mod = check_sal(
        "record Box\n  val: Int\n  when: Int\nend\n\
         choice Mode\n  Obj(in: Int)\nend\n\
         function fun(edit object: Box, val: Int, is: Mode) returns Int\n  effects none\ndo\n\
           let var: Int = val + object.val + object.when\n\
           object = Box(val: var, when: val)\n\
           match is\n    case Obj(package)\n      return var + package\n  end\n\
         end\n\
         function callKw(edit b: Box) returns Int\n  effects none\ndo\n\
           return fun(edit b, 3, Obj(in: 4))\n\
         end\n",
    );
    let kw_kt = emit_module(&kw_mod, EmitTarget::Kotlin).expect("emit kotlin keywords");
    for needle in [
        "var `val`: Long", "var `when`: Long", "this.`val` = src.`val`",
        "data class Obj(val `in`: Long) : Mode()",
        "fun `fun`(`object`: Box, `val`: Long, `is`: Mode): Long",
        "val `var`: Long = salAddI64(salAddI64(`val`, `object`.`val`), `object`.`when`)",
        "`object`.assignFrom(Box(`val` = `var`, `when` = `val`))",
        "val `package`: Long = __sal_m0.`in`",
        "return `fun`(b, 3L, Mode.Obj(`in` = 4L))",
    ] {
        assert!(kw_kt.contains(needle), "Kotlin keyword escape missing `{needle}`:\n{kw_kt}");
    }
}

#[test]
fn swift_and_kotlin_fail_closed_on_unsupported_constructs() {
    let cases = [
        ("Pool", "record R\n  p: Pool<Int>\nend\n"),
        ("List", "record R\n  xs: List<Int>\nend\n"),
        ("Map", "record R\n  m: Map<Int, Int>\nend\n"),
        ("listNew", "function f() returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  return listLength(xs)\nend\n"),
    ];
    for (needle, src) in cases {
        let m = check_sal(src);
        for (target, tname) in [(EmitTarget::Swift, "swift"), (EmitTarget::Kotlin, "kotlin")] {
            assert_emit_unsupported(&m, target, tname, needle);
        }
    }
    let must_mod = check_sal("must record Ticket\n  id: Int\nend\n");
    assert!(emit_module(&must_mod, EmitTarget::Swift).expect("emit swift must record").contains("public struct Ticket"));
    assert!(emit_module(&must_mod, EmitTarget::Kotlin).expect("emit kotlin must record").contains("data class Ticket("));
    let span = Span::default();
    let wrap = |expr: Expr| Module {
        items: vec![Item::Fn(FnDecl {
            sig: FnSig {
                is_unsafe: false,
                is_ghost: false, gpu_stage: None, link_name: None,
                type_params: Vec::new(),
                namespace: Vec::new(),
                visibility: sal_core::Visibility::Public,
                name: "f".to_string(),
                params: vec![Param { mode: ParamMode::Read, name: "x".to_string(), ty: TypeExpr::named("Int"), default: None, span }],
                ret: TypeExpr::named("Int"),
                effects: Default::default(),
                span,
            },
            export_name: None, contracts: Vec::new(),
            body: vec![Stmt::Return { value: Some(expr), span }],
            target_overrides: Vec::new(),
        })],
    };
    let old_m = wrap(Expr::Old { expr: Box::new(Expr::Var("x".to_string(), span)), span });
    let try_m = wrap(Expr::Try { expr: Box::new(Expr::Var("x".to_string(), span)), span });
    for target in [EmitTarget::Swift, EmitTarget::Kotlin] {
        assert!(emit_module(&old_m, target).is_err());
        assert!(emit_module(&try_m, target).is_err());
    }
    let scalar_edit_kt = parse_module("function bump(edit x: Int) returns Int\n  effects none\ndo\n  x = x + 1\n  return x\nend\n").expect("parse");
    assert!(emit_module(&scalar_edit_kt, EmitTarget::Kotlin).is_err());
    let alias_arg = CallArg { mode: ParamMode::Edit, name: None, expr: Expr::Var("a".to_string(), span), span };
    let mut rec_alias = parse_module("record A\n  v: Int\nend\nfunction two(edit x: A, edit y: A) returns Int\n  effects none\ndo\n  return x.v + y.v\nend\n").expect("parse");
    rec_alias.items.push(Item::Fn(FnDecl {
        sig: FnSig { is_unsafe: false, is_ghost: false, gpu_stage: None, link_name: None, type_params: Vec::new(), namespace: Vec::new(), visibility: sal_core::Visibility::Public, name: "bad".to_string(), params: Vec::new(), ret: TypeExpr::named("Int"), effects: Default::default(), span },
        export_name: None, contracts: Vec::new(),
        body: vec![
            Stmt::Let {
                mutable: true, name: "a".to_string(), ty: Some(TypeExpr::named("A")),
                value: Expr::Call { callee: "A".to_string(), args: vec![CallArg { mode: ParamMode::Read, name: Some("v".to_string()), expr: Expr::IntLit(1, span), span }], span, type_args: Vec::new() },
                span,
            },
            Stmt::Return { value: Some(Expr::Call { callee: "two".to_string(), args: vec![alias_arg.clone(), alias_arg], span, type_args: Vec::new() }), span },
        ],
        target_overrides: Vec::new(),
    }));
    for target in [EmitTarget::Swift, EmitTarget::Kotlin] {
        assert!(emit_module(&rec_alias, target).is_err());
    }
}

#[test]
fn ast_fuzzer_regressions_swift_self_assign_div_guard_and_kotlin_edit_record() {
    let sal = "\
record Rec0\n  f0: Int\nend\n\
choice Ch0\n  C0V0\n  C0V1(p0: Int)\nend\n\
function reset(edit r: Rec0) returns Unit\n  effects none\ndo\n  r = r\n  r = Rec0(f0: 42)\nend\n\
function runGuarded() returns Int\n  effects none\ndo\n\
  var __sal_sa: Int = 1\n  var __sal_sa_0: Int = 2\n  __sal_sa = __sal_sa\n  __sal_sa_0 = __sal_sa_0\n\
  var r = Rec0(f0: 5)\n  reset(edit r)\n  r.f0 = r.f0\n\
  var x: Int = r.f0 + __sal_sa + __sal_sa_0\n  x = x\n  let d: Int = 0\n\
  if (d != 0 and d != -1) and ((-32 / d) >= 0)\n    x = x + 100\n  end\n\
  if (d != 0 and d != -1) and ((-32 % d) >= 0)\n    x = x + 200\n  end\n\
  match C0V1(p0: 7)\n    case C0V0\n      x = x + 300\n    case C0V1(v)\n      x = x + v\n  end\n\
  return x\nend\n\
function remI64(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a % b\nend\n";
    let driver = "switch CommandLine.arguments[1] {\ncase \"ok\": print(runGuarded())\ncase \"rem_zero\": print(remI64(10, 0))\ncase \"rem_ov\": print(remI64(Int64.min, -1))\ndefault: fatalError()\n}\n";
    run_swift_bin("ast_reg", sal, driver, ("ok", "52"), &["rem_zero", "rem_ov"]);
    let m = check_sal(sal);
    let kt = emit_module(&m, EmitTarget::Kotlin).expect("emit ast_reg kotlin");
    assert!(kt.contains("fun assignFrom(src: Rec0)"), "Kotlin missing assignFrom:\n{kt}");
    assert!(kt.contains("r.assignFrom(Rec0(f0 = 42L))"), "Kotlin missing r.assignFrom:\n{kt}");
    assert!(!kt.contains("    r = Rec0("), "Kotlin must not reassign val edit param:\n{kt}");
}

#[test]
fn swift_and_kotlin_enforce_runtime_contracts_requires_ensures_old() {
    let common_sal = "\
record Account\n  id: Int\n  balance: Int\nend\n\
function requirePos(v: Int) returns Int\n  effects none\n  requires v > 0\ndo\n  return v * 2\nend\n\
function checkedReturn(tag: Int, v: Int) returns Int\n  effects none\n  ensures result >= 0\ndo\n  if tag == 0\n    return v\n  end\n  return v - 10\nend\n\
function transfer(edit from: Account, edit to: Account, amt: Int, corrupt: Bool) returns Int\n  effects none\n  requires from.id != to.id\n  requires amt > 0\n  ensures from.balance + to.balance == old(from.balance) + old(to.balance)\n  ensures old(from).id == from.id\n  ensures result == to.balance\ndo\n  from.balance = from.balance - amt\n  if corrupt\n    to.balance = to.balance + amt + 1\n  else\n    to.balance = to.balance + amt\n  end\n  return to.balance\nend\n\
function runTransfer(fromId: Int, toId: Int, initFrom: Int, initTo: Int, amt: Int, corrupt: Bool) returns Int\n  effects none\ndo\n  var a = Account(id: fromId, balance: initFrom)\n  var b = Account(id: toId, balance: initTo)\n  return transfer(edit a, edit b, amt, corrupt)\nend\n\
function bumpUnit(edit acc: Account, delta: Int, early: Bool, corrupt: Bool) returns Unit\n  effects none\n  requires delta >= 0\n  ensures acc.balance == old(acc.balance) + delta\ndo\n  if early\n    if corrupt\n      acc.balance = acc.balance + delta + 1\n    else\n      acc.balance = acc.balance + delta\n    end\n    return\n  end\n  if corrupt\n    acc.balance = acc.balance + delta - 1\n  else\n    acc.balance = acc.balance + delta\n  end\nend\n\
function runUnit(initBal: Int, delta: Int, early: Bool, corrupt: Bool) returns Int\n  effects none\ndo\n  var a = Account(id: 7, balance: initBal)\n  bumpUnit(edit a, delta, early, corrupt)\n  return a.balance\nend\n";
    let swift_sal = format!(
        "{common_sal}function bumpScalar(edit x: Int, delta: Int, corrupt: Bool) returns Unit\n  effects none\n  requires delta >= 0\n  ensures x == old(x) + delta\ndo\n  if corrupt\n    x = x + delta + 1\n  else\n    x = x + delta\n  end\nend\n\
function runBumpScalar(init: Int, delta: Int, corrupt: Bool) returns Int\n  effects none\ndo\n  var x: Int = init\n  bumpScalar(edit x, delta, corrupt)\n  return x\nend\n"
    );
    let swift_driver = r#"
switch CommandLine.arguments[1] {
case "ok": print("\(requirePos(5)),\(checkedReturn(0, 4)),\(checkedReturn(1, 15)),\(runTransfer(1, 2, 100, 50, 20, false)),\(runUnit(10, 5, true, false)),\(runUnit(10, 5, false, false)),\(runBumpScalar(10, 5, false))")
case "req_fail": print(requirePos(0))
case "ens_early": print(checkedReturn(0, -1))
case "ens_normal": print(checkedReturn(1, 5))
case "req_same_id": print(runTransfer(1, 1, 100, 50, 20, false))
case "old_record_fail": print(runTransfer(1, 2, 100, 50, 20, true))
case "unit_early_fail": print(runUnit(10, 5, true, true))
case "unit_end_fail": print(runUnit(10, 5, false, true))
case "scalar_edit_fail": print(runBumpScalar(10, 5, true))
default: fatalError("unknown case")
}
"#;
    run_swift_bin(
        "contracts", &swift_sal, swift_driver, ("ok", "10,4,5,70,15,15,15"),
        &["req_fail", "ens_early", "ens_normal", "req_same_id", "old_record_fail", "unit_early_fail", "unit_end_fail", "scalar_edit_fail"],
    );

    let kt_mod = check_sal(common_sal);
    let kt = emit_module(&kt_mod, EmitTarget::Kotlin).expect("emit kotlin contracts");
    for needle in [
        "if (!(((v) > (0L)))) throw IllegalStateException(\"SAL contract violation\")",
        "return run {",
        "val sal_res: Long =",
        "val sal_old_0: Long = from.balance",
        "val sal_old_2: Account = (from).deepCopy()",
        "if (!(((acc.balance) == (salAddI64(sal_old_0, delta))))) throw IllegalStateException(\"SAL contract violation\")",
    ] {
        assert!(kt.contains(needle), "Kotlin contract output missing `{needle}`:\n{kt}");
    }
    if let Some(kotlinc) = common::require_kotlinc() {
        let dir = TempDir::new("emit_kt_contracts");
        let kt_src = format!(
            "{kt}\nfun main(args: Array<String>) {{\n    when (args[0]) {{\n        \"ok\" -> println(\"${{requirePos(5L)}},${{checkedReturn(0L, 4L)}},${{checkedReturn(1L, 15L)}},${{runTransfer(1L, 2L, 100L, 50L, 20L, false)}},${{runUnit(10L, 5L, true, false)}},${{runUnit(10L, 5L, false, false)}}\")\n        \"req_fail\" -> println(requirePos(0L))\n        \"ens_early\" -> println(checkedReturn(0L, -1L))\n        \"ens_normal\" -> println(checkedReturn(1L, 5L))\n        \"old_record_fail\" -> println(runTransfer(1L, 2L, 100L, 50L, 20L, true))\n        \"unit_early_fail\" -> println(runUnit(10L, 5L, true, true))\n        \"unit_end_fail\" -> println(runUnit(10L, 5L, false, true))\n        else -> error(\"unknown\")\n    }}\n}}\n"
        );
        let (kt_path, jar_path) = (dir.path().join("Contracts.kt"), dir.path().join("contracts.jar"));
        fs::write(&kt_path, &kt_src).expect("write Contracts.kt");
        let comp = Command::new(&kotlinc).arg(&kt_path).args(["-include-runtime", "-d"]).arg(&jar_path).output().expect("spawn kotlinc");
        assert!(comp.status.success(), "kotlinc failed:\n{}\n--- KT ---\n{kt_src}", String::from_utf8_lossy(&comp.stderr));
        let ok = Command::new("java").args(["-jar"]).arg(&jar_path).arg("ok").output().expect("run java");
        assert!(ok.status.success(), "java ok failed: {}", String::from_utf8_lossy(&ok.stderr));
        assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "10,4,5,70,15,15");
        for tc in ["req_fail", "ens_early", "ens_normal", "old_record_fail", "unit_early_fail", "unit_end_fail"] {
            let out = Command::new("java").args(["-jar"]).arg(&jar_path).arg(tc).output().expect("run java trap");
            assert!(!out.status.success(), "kotlin `{tc}` should throw IllegalStateException");
        }
    }
}

#[test]
fn swift_keyword_escaping_typechecks_and_executes_reserved_identifiers() {
    let swiftc = common::find_swiftc().expect("swiftc must be installed to typecheck Swift keywords");
    let swift_keywords = [
        "default", "switch", "static", "self", "Self", "super", "guard", "defer", "protocol",
        "import", "in", "is", "class", "struct", "enum", "func", "var", "break", "continue",
        "repeat", "where", "throw", "throws", "try", "catch", "init", "deinit", "extension",
        "associatedtype", "typealias", "operator", "subscript", "public", "private", "internal",
        "fileprivate", "open", "inout", "nil", "for",
    ];
    let dir = TempDir::new("emit_swift_kw");
    let mut checked_count = 0usize;
    for kw in swift_keywords {
        let src = format!(
            "record Box_{kw}\n  {kw}: Int32\nend\n\
             function {kw}({kw}: Int32) returns Int32\n  effects none\ndo\n\
               var b = Box_{kw}({kw}: {kw})\n  return b.{kw} + 1\nend\n"
        );
        let Ok(parsed) = parse_module(&src) else { continue; };
        if check_module(&parsed).is_err() { continue; }
        checked_count += 1;
        let swift = emit_module(&parsed, EmitTarget::Swift)
            .unwrap_or_else(|e| panic!("emit Swift failed for `{kw}`: {e}"));
        let path = dir.path().join(format!("kw_{kw}.swift"));
        fs::write(&path, &swift).expect("write kw swift");
        let out = Command::new(&swiftc).args(["-typecheck"]).arg(&path).output().expect("spawn swiftc");
        assert!(out.status.success(), "swiftc -typecheck failed for `{kw}`:\n{}\n--- SWIFT ---\n{swift}", String::from_utf8_lossy(&out.stderr));
    }
    assert!(checked_count >= 35, "expected >=35 Swift keywords checked, got {checked_count}");
    let combined = "\
record KwBox\n  self: Int\n  Self: Int\n  default: Int\n  inout: Int\nend\n\
choice KwMode\n  guard(switch: Int)\n  defer\nend\n\
function static(edit self: KwBox, protocol: KwMode, class: Int) returns Int\n  effects none\ndo\n\
  let in: Int = self.self + self.Self + self.default + self.inout + class\n  self.self = in\n\
  match protocol\n    case guard(is)\n      return self.self + is\n    case defer\n      return self.self\n  end\nend\n\
function runKw() returns Int\n  effects none\ndo\n  var b = KwBox(self: 1, Self: 2, default: 3, inout: 4)\n  return static(edit b, guard(switch: 5), 6)\nend\n";
    assert_swift_ok("kw_combined", combined, "print(runKw())", "21");
}

#[test]
fn swift_and_kotlin_contracts_hygiene_defeat_shadowing() {
    let sal = "\
record HBox\n  v: Int\nend\n\
function bypassRes(sal_res: Int, bad: Bool) returns Int\n  effects none\n  ensures result == sal_res\ndo\n  if bad\n    return sal_res + 1\n  end\n  return sal_res\nend\n\
function bypassOld(edit b: HBox, bad: Bool) returns Int\n  effects none\n  ensures b.v == old(b.v) + 1\ndo\n  let sal_old_0: Int = 999\n  if bad\n    b.v = sal_old_0 + 1\n    return b.v\n  end\n  b.v = b.v + 1\n  return b.v + sal_old_0 - sal_old_0\nend\n\
function runOld(bad: Bool) returns Int\n  effects none\ndo\n  var b = HBox(v: 10)\n  return bypassOld(edit b, bad)\nend\n\
function bypassParam(x: Int) returns Int\n  effects none\n  ensures result > x\ndo\n  if true\n    let x: Int = -1000\n    return x + 1000\n  end\n  return x + 1\nend\n";
    let drv = "switch CommandLine.arguments[1] {\ncase \"ok\": print(\"\\(bypassRes(7, false)),\\(runOld(false)),\\(bypassParam(-5))\")\ncase \"res\": print(bypassRes(7, true))\ncase \"old\": print(runOld(true))\ncase \"param\": print(bypassParam(5))\ndefault: fatalError()\n}\n";
    run_swift_bin("hygiene", sal, drv, ("ok", "7,11,0"), &["res", "old", "param"]);
    let kt = emit_module(&check_sal(sal), EmitTarget::Kotlin).expect("emit kt hygiene");
    assert!(kt.contains("val sal_res_1: Long") && kt.contains("val sal_old_1: Long"), "{kt}");
    if let Some(kotlinc) = common::require_kotlinc() {
        let dir = TempDir::new("kt_hygiene");
        let (kp, jp) = (dir.path().join("H.kt"), dir.path().join("h.jar"));
        let src = format!("{kt}\nfun main(args: Array<String>) {{\n when(args[0]) {{ \"ok\" -> println(\"${{bypassRes(7L,false)}},${{runOld(false)}},${{bypassParam(-5L)}}\"); \"res\" -> bypassRes(7L,true); \"old\" -> runOld(true); \"param\" -> bypassParam(5L); else -> error(\"bad\") }}\n}}\n");
        fs::write(&kp, &src).expect("write H.kt");
        let c = Command::new(&kotlinc).arg(&kp).args(["-include-runtime", "-d"]).arg(&jp).output().expect("kotlinc");
        assert!(c.status.success(), "kotlinc failed:\n{}", String::from_utf8_lossy(&c.stderr));
        let ok = Command::new("java").args(["-jar"]).arg(&jp).arg("ok").output().expect("java");
        assert!(ok.status.success() && String::from_utf8_lossy(&ok.stdout).trim() == "7,11,0");
        for tc in ["res", "old", "param"] { assert!(!Command::new("java").args(["-jar"]).arg(&jp).arg(tc).output().expect("java").status.success(), "kt `{tc}` must trap"); }
    }
}
