//! Three-way differential checks for the checked AST interpreter.

mod common;
mod sal_interp_cases;

use sal_burnin::gen_ast::{generate_ast_program, render_ast_program};
use sal_burnin::gen_ast_eval::{EvalTrap, eval_ast_program};
use sal_burnin::rng::Rng;
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args, eval_sal_int_entry, eval_sal_source};
use sal_codegen::jit::JitError;
use sal_codegen::wasm::{WasmError, run_wasm_with_runtime};
use sal_codegen::{compile_module_native, compile_module_wasm};
use std::process::Command;
use std::sync::Mutex;

static RUNTIME: Mutex<()> = Mutex::new(());

fn parity(source: &str, function: &str, expected: Option<i64>) {
    let module = common::check_sal(source);
    let native = compile_module_native(&module).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("{e}\n{source}"));
    let jit_result = native.call_i64(function, &[]);
    let wasm_result = run_wasm_with_runtime(&wasm.bytes, function, &[]);
    if let Some(value) = expected {
        assert_eq!(jit_result.unwrap_or_else(|e| panic!("{e}\n{source}")), value, "{source}");
        assert_eq!(wasm_result.unwrap_or_else(|e| panic!("{e}\n{source}")), value, "{source}");
    } else {
        assert!(matches!(jit_result, Err(JitError::RuntimeTrap { .. })), "{jit_result:?}\n{source}");
        assert!(matches!(wasm_result, Err(WasmError::Trap { .. })), "{wasm_result:?}\n{source}");
    }
}

fn int(value: i64) -> EvalOutcome { EvalOutcome::Value(EvalValue::Int(value)) }

#[test]
fn generated_ast_agrees_with_reference_jit_and_wasm() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    for seed in 0x5a1_a570_0000_0000..0x5a1_a570_0000_0040 {
        let program = generate_ast_program(&mut Rng::new(seed), seed, seed % 5 == 4);
        let source = render_ast_program(&program);
        let expected = eval_ast_program(&program);
        let outcome = match expected {
            Ok(n) => int(n),
            Err(EvalTrap::IntOverflow | EvalTrap::DecimalArith) => EvalOutcome::Fault(SalFault::Overflow),
            Err(EvalTrap::DivByZero) => EvalOutcome::Fault(SalFault::DivByZero),
            Err(EvalTrap::CastOverflow) => EvalOutcome::Fault(SalFault::CastOverflow),
            Err(EvalTrap::Internal) => panic!("generated reference failed for seed {seed:#x}"),
        };
        assert_eq!(eval_sal_int_entry(&source).expect("interpreted source"), outcome, "{seed:#x}\n{source}");
        parity(&source, "entry", expected.ok());
    }
    for (body, fault) in [
        ("let n = 9223372036854775807\n return n + 1", SalFault::Overflow),
        ("let zero = 0\n return 10 / zero", SalFault::DivByZero),
        ("let n = 128\n return (n as Int8) as Int", SalFault::CastOverflow),
    ] {
        let source = format!("function entry() returns Int\ndo\n {body}\nend");
        assert_eq!(eval_sal_int_entry(&source).expect("checked trap"), EvalOutcome::Fault(fault), "{source}");
        parity(&source, "entry", None);
    }
}

#[test]
fn array_bounds_fuel_and_contract_faults() {
    let module = common::check_sal("function entry(values: Array<Int, 1>) returns Int\ndo\n return arrayGet(values, 1)\nend");
    assert_eq!(
        eval_checked_module_with_args(&module, "entry", &[EvalValue::List(vec![EvalValue::Int(3)])], 100).expect("entry"),
        EvalOutcome::Fault(SalFault::Bounds)
    );
    let loop_source = "function entry() returns Int\ndo\n while true\n end\n return 0\nend";
    assert_eq!(eval_sal_source(loop_source, "entry", 100).expect("entry"), EvalOutcome::Fault(SalFault::FuelExhausted));
    let bounded = "function entry() returns Int\n var n = 0\n while n < 3\n invariant forall i in 0..n => exists j in i..n => j == i\n decreases 3 - n\n n = n + 1\n end\n return n\nend";
    assert_eq!(eval_sal_int_entry(bounded).expect("bounded"), int(3));
    for bad in [bounded.replace("3 - n", "1"), bounded.replace("forall i", "n < 3 and forall i")] {
        assert_eq!(eval_sal_int_entry(&bad).expect("loop fault"), EvalOutcome::Fault(SalFault::Contract));
    }
    let contract = "function entry() returns Int\n ensures result > 0\ndo\n return 0\nend";
    assert_eq!(eval_sal_int_entry(contract).expect("entry"), EvalOutcome::Fault(SalFault::Contract));
    let countdown = "function entry() returns Int\n var i = 2\n while i >= 0\n decreases i\n i = i - 1\n end\n return i\nend";
    assert_eq!(eval_sal_int_entry(countdown).expect("countdown"), int(-1));
    for header in ["5..0\n invariant false", "0..2\n invariant i < 2"] {
        let src = format!("function entry() returns Int\n for i in {header}\n continue\n end\n return 0\nend");
        assert_eq!(eval_sal_int_entry(&src).expect("range"), EvalOutcome::Fault(SalFault::Contract));
    }
}

const PYTHON_DECIMAL: &str = r"
import decimal
import sys

d128 = decimal.Context(prec=34, Emin=-6143, Emax=6144, rounding=decimal.ROUND_HALF_EVEN, clamp=1)
exact = decimal.Context(prec=100)
for case in sys.argv[1:]:
    op, a, b = case.split()
    a, b = decimal.Decimal(a), decimal.Decimal(b)
    if op == 'lt':
        print(int(d128.compare(a, b) < 0))
        continue
    if op == 'div':
        print(format(d128.divide(a, b), 'f'))
        continue
    op = {'sub': 'subtract', 'mul': 'multiply'}.get(op, op)
    result = getattr(exact, op)(a, b).normalize(context=exact)
    rounded = getattr(d128, op)(a, b)
    sign, digits, exponent = result.as_tuple()
    if rounded != result or exponent < -28 or len(digits) + max(exponent, 0) > 34:
        print('overflow')
    else:
        print(format(result, 'f'))
";

fn python_decimal(cases: &[String]) -> Vec<String> {
    let output = Command::new("python3").args(["-c", PYTHON_DECIMAL]).args(cases).output().expect("start Python decimal oracle");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let lines: Vec<_> = String::from_utf8(output.stdout).expect("decimal oracle output").lines().map(str::to_owned).collect();
    assert_eq!(lines.len(), cases.len());
    lines
}

fn decimal_tuple(text: &str) -> (i128, u8) {
    let (whole, frac) = text.split_once('.').unwrap_or((text, ""));
    let frac = frac.trim_end_matches('0');
    (format!("{whole}{frac}").parse().expect("oracle coefficient"), u8::try_from(frac.len()).expect("oracle scale"))
}

#[test]
fn python_decimal128_cross_checks_exact_sal_operations() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let mut rng = Rng::new(0xdec1_1280);
    let mut cases: Vec<_> = [
        "add 0.1 0.2",
        "sub 9999999999999999999999999999999999 9999999999999999999999999999999998",
        "add 9999999999999999999999999999999999 1",
        "sub -9999999999999999999999999999999999 1",
        "mul 0.0000000000000000000000000001 0.1",
        "mul 10000000000000000000000.5 2",
        "lt -10000000000000000000000.5 -10000000000000000000000",
        "lt 0.0000000000000000000000000001 0",
        "div 1 8",
    ].into_iter().map(str::to_owned).collect();
    for index in 0..64 {
        let op = ["add", "sub", "mul", "lt"][index % 4];
        let a = i64::try_from(rng.range(2_000_001)).expect("small RNG bound") - 1_000_000;
        let b = i64::try_from(rng.range(2_000_001)).expect("small RNG bound") - 1_000_000;
        cases.push(format!("{op} {a}.00001 {b}.000001"));
    }
    for (case, expected) in cases.iter().zip(python_decimal(&cases)) {
        let parts: Vec<_> = case.split_whitespace().collect();
        let (symbol, return_ty) = match parts[0] {
            "add" => ("+", "Decimal"),
            "sub" => ("-", "Decimal"),
            "mul" => ("*", "Decimal"),
            "lt" => ("<", "Bool"),
            "div" => ("/", "Decimal"),
            _ => unreachable!(),
        };
        let expr = format!("function value() returns {return_ty}\ndo\n let left: Decimal = {}\n let right: Decimal = {}\n return left {symbol} right\nend\n", parts[1], parts[2]);
        if parts[0] == "div" {
            assert_eq!(expected, "0.125");
            assert!(eval_sal_source(&expr, "value", 100_000).expect_err("SAL forbids Decimal division").contains("without explicit rounding"));
            continue;
        }
        let (want, body, scalar) = if parts[0] == "lt" {
            let boolean = expected == "1";
            (EvalOutcome::Value(EvalValue::Bool(boolean)), "if value()\n return 1\n end\n return 0".into(), Some(i64::from(boolean)))
        } else if expected == "overflow" {
            (EvalOutcome::Fault(SalFault::Overflow), "let number = value()\n return number as Int".into(), None)
        } else {
            let (n, scale) = decimal_tuple(&expected);
            (EvalOutcome::Value(EvalValue::Decimal(n, scale)), format!("let want: Decimal = {expected}\n if value() == want\n return 1\n end\n return 0"), Some(1))
        };
        assert_eq!(eval_sal_source(&expr, "value", 100_000).expect("checked decimal"), want, "{case}");
        parity(&format!("{expr}function entry() returns Int\ndo\n {body}\nend"), "entry", scalar);
    }
}

#[test]
fn runtime_contracts_match_jit_and_wasm() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let base = r#"
record Account
  id: Int
  balance: Int
end

record DecAccount
  id: Int
  balance: Decimal
end

function reqPos(v: Int) returns Int
  requires v > 0
do
  return v * 2
end

function ensNonNeg(v: Int) returns Int
  ensures result >= 0
do
  return v - 10
end

function bump(edit x: Int, d: Int, bad: Int) returns Int
  requires d >= 0
  ensures x == old(x) + d
do
  x = x + d + bad
  return x
end

function moveFunds(edit a: Account, edit b: Account, amt: Int, bad: Int) returns Int
  requires a.id != b.id
  ensures a.balance + b.balance == old(a.balance) + old(b.balance)
do
  a.balance = a.balance - amt
  b.balance = b.balance + amt + bad
  return b.balance
end

function moveDec(edit a: DecAccount, edit b: DecAccount, bad: Int) returns Int
  ensures a.balance + b.balance == old(a.balance) + old(b.balance)
do
  let amt: Decimal = 2.5
  a.balance = a.balance - amt
  if bad != 0
    b.balance = b.balance + amt + 0.1
  else
    b.balance = b.balance + amt
  end
  return 1
end
"#;
    let cases = [
        ("return reqPos(5)", Some(10)),
        ("return reqPos(0)", None),
        ("return reqPos(-1)", None),
        ("return ensNonNeg(12)", Some(2)),
        ("return ensNonNeg(5)", None),
        ("let mut x = 10\n return bump(edit x, 4, 0)", Some(14)),
        ("let mut x = 10\n return bump(edit x, 4, 1)", None),
        ("let mut a = Account(id: 1, balance: 50)\n let mut b = Account(id: 2, balance: 20)\n return moveFunds(edit a, edit b, 15, 0)", Some(35)),
        ("let mut a = Account(id: 1, balance: 50)\n let mut b = Account(id: 2, balance: 20)\n return moveFunds(edit a, edit b, 15, 1)", None),
        ("let mut a = DecAccount(id: 1, balance: 10.5)\n let mut b = DecAccount(id: 2, balance: 4.5)\n return moveDec(edit a, edit b, 0)", Some(1)),
        ("let mut a = DecAccount(id: 1, balance: 10.5)\n let mut b = DecAccount(id: 2, balance: 4.5)\n return moveDec(edit a, edit b, 1)", None),
    ];
    for (body, want) in cases {
        let src = format!("{base}\nfunction entry() returns Int\ndo\n {body}\nend\n");
        let expected_outcome = match want {
            Some(v) => EvalOutcome::Value(EvalValue::Int(v)),
            None => EvalOutcome::Fault(SalFault::Contract),
        };
        assert_eq!(eval_sal_int_entry(&src).expect("interp"), expected_outcome, "{body}");
        parity(&src, "entry", want);
    }
    let bytes_old_src = r#"
function grow(edit b: Bytes) returns Int
  effects [alloc]
  ensures bytesLength(b) == old(bytesLength(b)) + 1
do
  let _ = bytesPush(b, 7)
  return bytesLength(b)
end
function entry() returns Int
  effects [alloc]
do
  let mut b = bytesNew()
  return grow(edit b)
end
"#;
    assert_eq!(eval_sal_int_entry(bytes_old_src).expect("bytes old"), EvalOutcome::Value(EvalValue::Int(1)));
}

/// SAL 1.1.5 Wave 0A: the `Bytes` <-> `String` builtins agree with the JIT, faults included
/// (invalid UTF-8 is a `cast` fault, an out-of-range slice a `bounds` one; WASM refuses `Bytes`).
#[test]
fn bytes_string_builtins_agree_with_the_jit() {
    let _guard = RUNTIME.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let cases: [(&str, Result<i64, SalFault>); 6] = [
        ("let b = bytesFromString(\"hello\")\n let s = bytesToString(b)\n return bytesLength(b) * 10 + stringLength(s)", Ok(55)),
        ("let b = bytesFromString(\"abcdef\")\n let p = bytesSlice(b, 1, 4)\n return bytesLength(p) * 1000 + (bytesGet(p, 2) as Int)", Ok(3100)),
        ("let b = bytesFromString(\"ab\")\n let n = bytesAppend(b, b)\n return n * 1000 + (bytesGet(b, 3) as Int)", Ok(4098)),
        ("let a = bytesFromString(\"ab\")\n let c = bytesFromString(\"cd\")\n let n = bytesAppend(a, c)\n return n * 1000 + (bytesGet(a, 2) as Int)", Ok(4099)),
        ("let b = bytesFromString(\"ok\")\n let _ = bytesPush(b, 255)\n return stringLength(bytesToString(b))", Err(SalFault::CastOverflow)),
        ("let b = bytesFromString(\"abc\")\n return bytesLength(bytesSlice(b, 2, 4))", Err(SalFault::Bounds)),
    ];
    for (body, want) in cases {
        let src = format!("function entry() returns Int\n  effects [alloc]\ndo\n {body}\nend\n");
        let value = want.as_ref().ok().copied();
        let outcome = want.map_or_else(EvalOutcome::Fault, int);
        assert_eq!(eval_sal_int_entry(&src).expect("interpreted source"), outcome, "{body}");
        let native = compile_module_native(&common::check_sal(&src)).unwrap_or_else(|e| panic!("{e}\n{src}"));
        match (native.call_i64("entry", &[]), value) {
            (Ok(got), Some(v)) => assert_eq!(got, v, "{body}"),
            (got, None) => assert!(matches!(got, Err(JitError::RuntimeTrap { .. })), "{got:?}\n{body}"),
            (got, want) => panic!("{body}: JIT {got:?}, want {want:?}"),
        }
    }
}
