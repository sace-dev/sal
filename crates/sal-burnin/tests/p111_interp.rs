//! Interpreter semantics for the Phase 1.1.1 frontend features.

use sal_burnin::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args, eval_sal_source};

fn run(src: &str) -> EvalOutcome {
    eval_sal_source(src, "entry", 100_000).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn value(src: &str) -> EvalValue {
    match run(src) {
        EvalOutcome::Value(v) => v,
        EvalOutcome::Fault(f) => panic!("unexpected fault {f:?}\n{src}"),
    }
}

fn fault(src: &str) -> SalFault {
    match run(src) {
        EvalOutcome::Fault(f) => f,
        EvalOutcome::Value(v) => panic!("expected fault, got {v:?}\n{src}"),
    }
}

#[test]
fn bitwise_ops_follow_exact_two_complement_semantics() {
    assert_eq!(
        value("function entry() returns Int\n  let a = 0b1100\n  let b = 0b1010\n  return (a & b) * 100 + (a | b) * 10 + (a ^ b)\nend\n"),
        EvalValue::Int(8 * 100 + 14 * 10 + 6)
    );
    assert_eq!(value("function entry() returns Int\n  return ~0\nend\n"), EvalValue::Int(-1));
    assert_eq!(value("function entry() returns UInt8\n  let x: UInt8 = 0x0F\n  return ~x\nend\n"), EvalValue::UInt8(0xF0));
    assert_eq!(value("function entry() returns UInt8\n  let x: UInt8 = 1 << 7\n  return x\nend\n"), EvalValue::UInt8(128));
    // Bits shifted out are discarded; only the count is checked.
    assert_eq!(value("function entry() returns Int8\n  let x: Int8 = 0x40\n  return x << 1\nend\n"), EvalValue::Int8(i8::MIN));
}

#[test]
fn right_shift_is_arithmetic_for_signed_and_logical_for_unsigned() {
    assert_eq!(value("function entry() returns Int8\n  let x: Int8 = -128\n  return x >> 7\nend\n"), EvalValue::Int8(-1));
    assert_eq!(value("function entry() returns UInt8\n  let x: UInt8 = 0x80\n  return x >> 7\nend\n"), EvalValue::UInt8(1));
    assert_eq!(value("function entry() returns Int\n  return -16 >> 2\nend\n"), EvalValue::Int(-4));
    assert_eq!(
        value("function entry() returns UInt32\n  let x: UInt32 = 0xF000_0000\n  let n: UInt32 = 28\n  return x >> n\nend\n"),
        EvalValue::UInt32(0xF)
    );
}

#[test]
fn shift_and_rotate_counts_trap_outside_bit_width() {
    let shift = |ty: &str, count: &str| {
        format!("function entry() returns {ty}\n  let x: {ty} = 1\n  let n: {ty} = {count}\n  return x << n\nend\n")
    };
    assert_eq!(fault(&shift("UInt128", "UInt128::MAX")), SalFault::Overflow);
    assert_eq!(
        fault("function entry() returns UInt128\n let x: UInt128 = 1\n let n: UInt128 = 0x80000000000000000000000000000000\n return rotateLeft(x, n)\nend\n"),
        SalFault::Overflow
    );
    assert_eq!(fault(&shift("Int", "64")), SalFault::Overflow);
    assert_eq!(fault(&shift("Int", "-1")), SalFault::Overflow);
    assert_eq!(fault(&shift("UInt8", "8")), SalFault::Overflow);
    assert_eq!(value(&shift("UInt8", "7")), EvalValue::UInt8(128));
    assert_eq!(
        fault("function entry() returns Int16\n  let x: Int16 = 1\n  let n: Int16 = 16\n  return x >> n\nend\n"),
        SalFault::Overflow
    );
    assert_eq!(
        fault("function entry() returns UInt8\n  let x: UInt8 = 1\n  let n: UInt8 = 8\n  return rotateLeft(x, n)\nend\n"),
        SalFault::Overflow
    );
    assert_eq!(
        fault("function entry() returns Int\n  let n = -1\n  return rotateRight(5, n)\nend\n"),
        SalFault::Overflow
    );
}

#[test]
fn rotates_wrap_bits_around_the_width() {
    assert_eq!(
        value("function entry() returns UInt8\n  let x: UInt8 = 0b1000_0001\n  return rotateLeft(x, 1)\nend\n"),
        EvalValue::UInt8(0b0000_0011)
    );
    assert_eq!(
        value("function entry() returns UInt16\n  let x: UInt16 = 1\n  let n: UInt32 = 1\n  return rotateRight(x, n)\nend\n"),
        EvalValue::UInt16(0x8000)
    );
    assert_eq!(
        value("function entry() returns Int8\n  let x: Int8 = -128\n  return rotateLeft(x, 1)\nend\n"),
        EvalValue::Int8(1)
    );
}

#[test]
fn for_range_break_and_continue_execute() {
    let src = "function entry() returns Int\n  var total = 0\n  for index in 0..100\n    if index % 2 == 1\n      continue\n    end\n    if index >= 10\n      break\n    end\n    total = total + index\n  end\n  return total\nend\n";
    assert_eq!(value(src), EvalValue::Int(2 + 4 + 6 + 8));
    assert_eq!(
        value("function entry() returns Int\n  var n = 0\n  while true\n    n = n + 1\n    if n < 5\n      continue\n    end\n    break\n  end\n  return n\nend\n"),
        EvalValue::Int(5)
    );
    // Empty and reversed ranges run zero times; the end bound is exclusive.
    assert_eq!(value("function entry() returns Int\n  var n = 0\n  for i in 5..5\n    n = n + 1\n  end\n  for i in 9..2\n    n = n + 1\n  end\n  return n\nend\n"), EvalValue::Int(0));
    assert_eq!(
        value("function entry() returns UInt8\n  let top: UInt8 = 255\n  var last: UInt8 = 0\n  for i in 250..top\n    last = i\n  end\n  return last\nend\n"),
        EvalValue::UInt8(254)
    );
    // `return` inside a nested loop leaves the function.
    assert_eq!(
        value("function entry() returns Int\n  for i in 0..10\n    for j in 0..10\n      if i * j == 12\n        return i * 100 + j\n      end\n    end\n  end\n  return -1\nend\n"),
        EvalValue::Int(206)
    );
}

#[test]
fn if_and_match_expressions_produce_branch_values() {
    let sign = |x: i64| {
        value(&format!(
            "function sign(x: Int) returns Int\n  return if x > 0\n    1\n  else if x < 0\n    -1\n  else\n    0\n  end\nend\nfunction entry() returns Int\n  return sign({x})\nend\n"
        ))
    };
    assert_eq!(sign(9), EvalValue::Int(1));
    assert_eq!(sign(-4), EvalValue::Int(-1));
    assert_eq!(sign(0), EvalValue::Int(0));
    let light = "choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\nfunction wait(light: Light) returns Int\n  let base = match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      let doubled = seconds * 2\n      doubled + 1\n  end\n  return base\nend\n";
    assert_eq!(value(&format!("{light}function entry() returns Int\n  return wait(Green(seconds: 20))\nend\n")), EvalValue::Int(41));
    assert_eq!(value(&format!("{light}function entry() returns Int\n  return wait(Amber)\nend\n")), EvalValue::Int(5));
    // The branch value takes the expected type of its position.
    assert_eq!(
        value("function entry() returns UInt8\n  let x: UInt8 = if true\n    200\n  else\n    1\n  end\n  return x\nend\n"),
        EvalValue::UInt8(200)
    );
}

#[test]
fn diverging_branches_unwind_through_expressions() {
    let early = "function f(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 100\n  end\n  return y + 1\nend\n";
    assert_eq!(value(&format!("{early}function entry() returns Int\n  return f(5)\nend\n")), EvalValue::Int(6));
    assert_eq!(value(&format!("{early}function entry() returns Int\n  return f(-5)\nend\n")), EvalValue::Int(100));
    // `continue` and `break` inside a branch expression drive the enclosing loop.
    assert_eq!(
        value("function entry() returns Int\n  var total = 0\n  for i in 0..10\n    total = total + if i == 3\n      continue\n    else if i > 5\n      break\n    else\n      i\n    end\n  end\n  return total\nend\n"),
        EvalValue::Int(1 + 2 + 4 + 5)
    );
}

#[test]
fn array_literals_get_set_and_length_execute() {
    assert_eq!(
        value("function entry() returns Int\n  var xs = [10, 20, 30]\n  arraySet(edit xs, 1, 25)\n  var total = 0\n  for i in 0..arrayLength(xs)\n    total = total + arrayGet(xs, i)\n  end\n  return total\nend\n"),
        EvalValue::Int(65)
    );
    // Elements take the annotated width; 32-bit indices address them.
    assert_eq!(
        value("function entry() returns UInt8\n  var xs: Array<UInt8, 3> = [1, 2, 3]\n  let i: UInt32 = 2\n  arraySet(edit xs, i, 250)\n  let j: Int32 = 2\n  return arrayGet(xs, j)\nend\n"),
        EvalValue::UInt8(250)
    );
    // `arraySet` through an `edit` parameter writes back to the caller's array.
    assert_eq!(
        value("function bump(edit xs: Array<Int, 2>, i: Int32) returns Unit\n  let next = arrayGet(xs, i) + 1\n  arraySet(edit xs, i, next)\n  return Unit\nend\nfunction entry() returns Int\n  var xs = [5, 7]\n  bump(edit xs, 1)\n  return arrayGet(xs, 1)\nend\n"),
        EvalValue::Int(8)
    );
}

#[test]
fn array_get_and_set_trap_out_of_bounds() {
    assert_eq!(fault("function entry() returns Int\n  let xs = [1, 2, 3]\n  let i = 3\n  return arrayGet(xs, i)\nend\n"), SalFault::Bounds);
    assert_eq!(fault("function entry() returns Int\n  let xs = [1, 2, 3]\n  let i: Int32 = -1\n  return arrayGet(xs, i)\nend\n"), SalFault::Bounds);
    assert_eq!(fault("function entry() returns Int\n  var xs = [1, 2, 3]\n  let i: UInt32 = 3\n  arraySet(edit xs, i, 9)\n  return 0\nend\n"), SalFault::Bounds);
}

#[test]
fn disjoint_field_edits_write_back_independently() {
    let src = "record Account\n  balance: Int\nend\nrecord Bank\n  low: Account\n  high: Account\nend\n\
function move(edit from: Account, edit to: Account, amount: Int) returns Unit\n  from.balance = from.balance - amount\n  to.balance = to.balance + amount\n  return Unit\nend\n\
function entry() returns Int\n  var bank = Bank(low: Account(balance: 100), high: Account(balance: 7))\n  move(edit bank.low, edit bank.high, 30)\n  return bank.low.balance * 1000 + bank.high.balance\nend\n";
    assert_eq!(value(src), EvalValue::Int(70 * 1000 + 37));
}

#[test]
fn test_runner_reports_passing_and_failing_assertions() {
    use sal_burnin::sal_interp::eval_sal_tests;
    let src = "function add(a: Int, b: Int) returns Int\n  return a + b\nend\n\
test \"passes\"\n  assertEq(add(2, 3), 5)\n  assert(add(1, 1) == 2)\nend\n\
test \"assert fails\"\n  assert(add(1, 1) == 3)\nend\n\
test \"assertEq fails\"\n  let x: UInt8 = 7\n  assertEq(x, 8)\nend\n\
test \"early return passes\"\n  if add(1, 2) == 3\n    return\n  end\n  assert(false)\nend\n";
    let results = eval_sal_tests(src, 10_000).expect("tests run");
    let names: Vec<&str> = results.iter().map(|(name, _)| name.as_str()).collect();
    assert_eq!(names, ["passes", "assert fails", "assertEq fails", "early return passes"]);
    assert_eq!(results[0].1, EvalOutcome::Value(EvalValue::Unit));
    assert_eq!(results[1].1, EvalOutcome::Fault(SalFault::Runtime("assertion failed".to_string())));
    assert_eq!(results[2].1, EvalOutcome::Fault(SalFault::Runtime("assertion failed: UInt8(7) != UInt8(8)".to_string())));
    assert_eq!(results[3].1, EvalOutcome::Value(EvalValue::Unit));
}

#[test]
fn assertions_trap_inside_functions() {
    assert_eq!(value("function entry() returns Int\n  assertEq(2 + 2, 4)\n  assert(true)\n  return 1\nend\n"), EvalValue::Int(1));
    assert_eq!(
        fault("function entry() returns Int\n  assertEq(2 + 2, 5)\n  return 1\nend\n"),
        SalFault::Runtime("assertion failed: Int(4) != Int(5)".to_string())
    );
}

#[test]
fn namespaced_items_execute_through_qualified_names() {
    use sal_burnin::sal_interp::eval_sal_tests;
    let src = "namespace shapes\n  choice Shape\n    Square(side: Int)\n    Rect(w: Int, h: Int)\n  end\n  private function square(n: Int) returns Int\n    return n * n\n  end\n  function area(s: Shape) returns Int\n    return match s\n      case Square(side)\n        square(side)\n      case Rect(w, h)\n        w * h\n    end\n  end\n  test \"square area\"\n    assertEq(area(Square(side: 4)), 16)\n  end\nend\n\
namespace other\n  function area() returns Int\n    return 1\n  end\nend\n\
function entry() returns Int\n  return shapes::area(shapes::Rect(w: 2, h: 5)) + other::area()\nend\n";
    assert_eq!(value(src), EvalValue::Int(11));
    let results = eval_sal_tests(src, 10_000).expect("tests run");
    assert_eq!(results, vec![("shapes::square area".to_string(), EvalOutcome::Value(EvalValue::Unit))]);
}

#[test]
fn p1_8_structural_equality_compares_decimals_by_value_and_bytes_by_content() {
    let rec = "record Price\n  amount: Decimal\nend\n";
    assert_eq!(
        value("function entry() returns Int\n  let a: Decimal = 1.0\n  let b: Decimal = 1.00\n  assertEq(a, b)\n  return 1\nend\n"),
        EvalValue::Int(1)
    );
    assert_eq!(
        value(&format!("{rec}function entry() returns Bool\n  assertEq(Price(amount: 1.0), Price(amount: 1.00))\n  return Price(amount: 2.50) == Price(amount: 2.5)\nend\n")),
        EvalValue::Bool(true)
    );
    assert_eq!(
        value(&format!("{rec}function entry() returns Bool\n  return Price(amount: 2.51) != Price(amount: 2.5)\nend\n")),
        EvalValue::Bool(true)
    );
    let bytes = "function entry() returns Bool\n  effects [alloc]\ndo\n  let a = bytesNew()\n  let b = bytesNew()\n  let n = bytesPush(a, 7)\n  let m = bytesPush(b, 7)\n  assertEq(a, b)\n  return a == b\nend\n";
    assert_eq!(value(bytes), EvalValue::Bool(true));
    // An untyped array literal on the left takes the right operand's element type.
    assert_eq!(
        value("function entry() returns Bool\n  let xs: Array<UInt8, 2> = [1, 2]\n  assertEq([1, 2], xs)\n  return [1, 2] == xs\nend\n"),
        EvalValue::Bool(true)
    );
    assert!(matches!(
        fault("function entry() returns Int\n  let a: Decimal = 1.0\n  let b: Decimal = 1.01\n  assertEq(a, b)\n  return 1\nend\n"),
        SalFault::Runtime(_)
    ));
}

#[test]
fn p1_9_array_literal_elements_take_the_first_elements_type() {
    // `100` becomes `UInt8` like `x`, so the addition overflows `UInt8`.
    assert_eq!(
        fault("function entry() returns UInt8\n  let x: UInt8 = 200\n  let xs = [x, 100]\n  return arrayGet(xs, 1) + 200\nend\n"),
        SalFault::Overflow
    );
    assert_eq!(
        value("function entry() returns UInt8\n  let x: UInt8 = 200\n  let xs = [x, 100]\n  return arrayGet(xs, 1)\nend\n"),
        EvalValue::UInt8(100)
    );
}

#[test]
fn p1_10_old_snapshots_fault_only_on_the_taken_ensures_branch() {
    let guarded = |cond: &str| {
        format!("function f(d: Int) returns Int\n  ensures if {cond}\n    old(10 / d) > 0\n  else\n    true\n  end\n  return 0\nend\nfunction entry() returns Int\n  return f(0)\nend\n")
    };
    assert_eq!(value(&guarded("d != 0")), EvalValue::Int(0));
    assert_eq!(fault(&guarded("d == 0")), SalFault::DivByZero);
    let bounds = "function f(edit xs: Array<Int, 2>, i: Int) returns Int\n  ensures if i < 2\n    old(arrayGet(xs, i)) >= 0\n  else\n    true\n  end\n  return 0\nend\nfunction entry() returns Int\n  var xs = [1, 2]\n  return f(edit xs, 5)\nend\n";
    assert_eq!(value(bounds), EvalValue::Int(0));
}

#[test]
fn p2_14_rotate_takes_its_expected_integer_type() {
    assert_eq!(value("function entry() returns UInt8\n  return rotateLeft(128, 1)\nend\n"), EvalValue::UInt8(1));
    assert_eq!(value("function entry() returns UInt8\n  let x: UInt8 = rotateRight(1, 1)\n  return x\nend\n"), EvalValue::UInt8(128));
}

#[test]
fn zero_counts_use_the_operand_width() {
    for (ty, x, leading, trailing) in [
        ("Int8", -128, 0, 7), ("Int16", -1, 0, 0), ("Int32", 1, 31, 0),
        ("Int", 0, 64, 64), ("UInt8", 0, 8, 8), ("UInt16", 16, 11, 4),
        ("UInt32", 0, 32, 32), ("UInt64", 8, 60, 3),
    ] {
        let src = format!("function entry() returns Int\n let x: {ty} = {x}\n return leadingZeros(x) * 100 + trailingZeros(x)\nend\n");
        assert_eq!(value(&src), EvalValue::Int(leading * 100 + trailing));
    }
}

/// Evaluate `entry` of `src` unchecked: the checker rejects `Float` / `Decimal` <-> 128-bit casts
/// up front, but on unchecked modules (fuzzers, raw backends) the interpreter must still trap
/// exactly where the backends do.
fn unchecked(src: &str) -> EvalOutcome {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("{e:?}\n{src}"));
    eval_checked_module_with_args(&module, "entry", &[], 100_000).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

/// `Float` <-> `Int128` / `UInt128` casts share `sal_core::numeric`'s exact bounds with the
/// backends: no saturation, the full `[2^127, 2^128)` `UInt128` range both ways, and `Decimal`
/// through the runtime's 64-bit carrier.
#[test]
fn wide_float_and_decimal_casts_use_the_shared_bounds() {
    let ok = |src: String, want: EvalValue| assert_eq!(unchecked(&src), EvalOutcome::Value(want), "{src}");
    let trap = |src: String| assert_eq!(unchecked(&src), EvalOutcome::Fault(SalFault::CastOverflow), "{src}");
    let f = |ty: &str, ret: &str, body: &str| {
        format!("function entry() returns {ret} do\n  let t: {ty} = 9223372036854775808.0\n  let two: {ty} = 2.0\n  let three: {ty} = 3.0\n  let m = -t\n  let z = t - t\n{body}end\n")
    };
    for ty in ["Float64", "Float32"] {
        ok(f(ty, "UInt128", "  return (t * t * three) as UInt128\n"), EvalValue::UInt128(3 << 126));
        ok(f(ty, "Int128", "  return (m * t * two) as Int128\n"), EvalValue::Int128(i128::MIN));
        for (ret, body) in [
            ("Int128", "  return (t * t * two) as Int128\n"),
            ("Int128", "  return (t * t * t) as Int128\n"),
            ("Int128", "  return (m * t * t) as Int128\n"),
            ("Int128", "  return (z / z) as Int128\n"),
            ("Int128", "  return (t / z) as Int128\n"),
            ("UInt128", "  return (t * t * t) as UInt128\n"),
            ("UInt128", "  return m as UInt128\n"),
            ("UInt128", "  return (z / z) as UInt128\n"),
        ] {
            trap(f(ty, ret, body));
        }
    }
    trap(f("Float64", "UInt128", "  return (t * t * two * two) as UInt128\n"));
    let u = |ret: &str| format!("function entry() returns {ret} do\n  let u: UInt128 = 0xC0000000000000000000000000000000\n  return u as {ret}\nend\n");
    ok(u("Float64"), EvalValue::Float64(3.0 * 2_f64.powi(126)));
    ok(u("Float32"), EvalValue::Float32(3.0 * 2_f32.powi(126)));
    // `u128::MAX` rounds to `2^128`, past the largest `Float32`.
    let max = "function entry() returns Float32 do\n  let u: UInt128 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF\n  return u as Float32\nend\n";
    ok(max.to_owned(), EvalValue::Float32(f32::INFINITY));
    let dec = |ret: &str| format!("function entry() returns {ret} do\n  let d: Decimal = 10000000000000000000.5\n  return d as {ret}\nend\n");
    ok(dec("UInt128"), EvalValue::UInt128(10_000_000_000_000_000_000));
    trap(dec("Int128"));
}
