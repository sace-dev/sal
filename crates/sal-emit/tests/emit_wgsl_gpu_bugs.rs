mod common;

use common::emit_checked;
use sal_emit::EmitTarget;

fn check_and_emit(src: &str) -> String {
    emit_checked(src, EmitTarget::Wgsl)
}

fn helper_block<'a>(wgsl: &'a str, sig: &str) -> &'a str {
    let start = wgsl.find(sig).unwrap_or_else(|| panic!("missing `{sig}` in:\n{wgsl}"));
    let rest = &wgsl[start..];
    let end = rest.find("\n}\n").map_or(rest.len(), |idx| idx + 3);
    &rest[..end]
}

fn model_sal_mul_i32(a: i32, b: i32) -> Option<i32> {
    if a == 0 || b == 0 {
        return Some(0);
    }
    let neg = (a < 0) != (b < 0);
    let ua = if a < 0 { 0u32.wrapping_sub(a.cast_unsigned()) } else { a.cast_unsigned() };
    let ub = if b < 0 { 0u32.wrapping_sub(b.cast_unsigned()) } else { b.cast_unsigned() };
    let (a_hi, a_lo) = (ua >> 16, ua & 0xffff);
    let (b_hi, b_lo) = (ub >> 16, ub & 0xffff);
    if a_hi != 0 && b_hi != 0 {
        return None;
    }
    let mid = a_hi.wrapping_mul(b_lo).wrapping_add(a_lo.wrapping_mul(b_hi));
    if (mid >> 16) != 0 {
        return None;
    }
    let lo = a_lo.wrapping_mul(b_lo);
    let prod = lo.wrapping_add(mid << 16);
    if prod < lo {
        return None;
    }
    if neg {
        if prod > 2_147_483_648 {
            return None;
        }
        return Some(0u32.wrapping_sub(prod).cast_signed());
    }
    if prod > 2_147_483_647 {
        return None;
    }
    Some(prod.cast_signed())
}

fn model_sal_mul_u32(a: u32, b: u32) -> Option<u32> {
    let (a_hi, a_lo) = (a >> 16, a & 0xffff);
    let (b_hi, b_lo) = (b >> 16, b & 0xffff);
    if a_hi != 0 && b_hi != 0 {
        return None;
    }
    let mid = a_hi.wrapping_mul(b_lo).wrapping_add(a_lo.wrapping_mul(b_hi));
    if (mid >> 16) != 0 {
        return None;
    }
    let lo = a_lo.wrapping_mul(b_lo);
    let prod = lo.wrapping_add(mid << 16);
    if prod < lo {
        return None;
    }
    Some(prod)
}

#[test]
fn mul_i32_and_mul_u32_algorithms_match_checked_mul_on_boundary_grid() {
    let i32_edges = [
        i32::MIN, i32::MIN + 1, -65_536, -65_535, -46_341, -46_340, -32_768,
        -2, -1, 0, 1, 2, 32_768, 46_340, 46_341, 65_535, 65_536, i32::MAX - 1, i32::MAX,
    ];
    for &a in &i32_edges {
        for &b in &i32_edges {
            assert_eq!(model_sal_mul_i32(a, b), a.checked_mul(b), "i32 mul ({a}, {b})");
            let ua = a.cast_unsigned();
            let ub = b.cast_unsigned();
            let add_ov = (((ua.wrapping_add(ub) ^ ua) & (ua.wrapping_add(ub) ^ ub)) & 0x8000_0000) != 0;
            assert_eq!(add_ov, a.checked_add(b).is_none(), "i32 add ({a}, {b})");
            let sub_ov = (((ua ^ ub) & (ua ^ ua.wrapping_sub(ub))) & 0x8000_0000) != 0;
            assert_eq!(sub_ov, a.checked_sub(b).is_none(), "i32 sub ({a}, {b})");
        }
        assert_eq!(a.cast_unsigned() == 0x8000_0000, a.checked_neg().is_none(), "i32 neg ({a})");
    }
    let u32_edges = [
        0u32, 1, 2, 65_535, 65_536, 65_537, 65_538, 0x8000_0000, u32::MAX - 1, u32::MAX,
    ];
    for &a in &u32_edges {
        for &b in &u32_edges {
            assert_eq!(model_sal_mul_u32(a, b), a.checked_mul(b), "u32 mul ({a}, {b})");
        }
    }
    for (a, b, expected) in [(-17i32, 5i32, -2i32), (17, -5, 2), (-17, -5, -2), (i32::MIN, 2, 0)] {
        let q = a / b;
        assert_eq!(a - q * b, expected, "rem ({a}, {b})");
    }
}

#[test]
fn mul_i32_and_mul_u32_are_division_free_and_signed_ops_avoid_ub() {
    let src = "\
function mulCases(a: Int32, b: Int32, n: Int32) returns Int32
  effects none
do
  let ov: Int32 = (46341 as Int32) * (46341 as Int32)
  let minNeg: Int32 = (-2147483648 as Int32) * (-1 as Int32)
  var acc: Int32 = a + b - (-a)
  var i: Int32 = 0
  while i < n
    acc = acc * b
    i = i + 1
  end
  return acc + ov + minNeg
end
function mulU32Loop(a: UInt32, b: UInt32) returns UInt32
  effects none
do
  return a * b
end
";
    let wgsl = check_and_emit(src);

    let mul_i32 = helper_block(&wgsl, "fn sal_mul_i32(a: i32, b: i32) -> i32");
    assert!(!mul_i32.contains('/'), "sal_mul_i32 must not use division:\n{mul_i32}");
    for needle in [
        "bitcast<u32>(a)",
        "ua >> 16u",
        "ua & 0xffffu",
        "mid >> 16u",
        "prod < lo",
        "2147483648u",
        "2147483647u",
        "bitcast<i32>(0u - prod)",
    ] {
        assert!(mul_i32.contains(needle), "sal_mul_i32 missing `{needle}`:\n{mul_i32}");
    }

    let mul_u32 = helper_block(&wgsl, "fn sal_mul_u32(a: u32, b: u32) -> u32");
    assert!(!mul_u32.contains('/'), "sal_mul_u32 must not use division:\n{mul_u32}");
    for needle in ["a >> 16u", "a & 0xffffu", "mid >> 16u", "prod < lo"] {
        assert!(mul_u32.contains(needle), "sal_mul_u32 missing `{needle}`:\n{mul_u32}");
    }

    let add_i32 = helper_block(&wgsl, "fn sal_add_i32(a: i32, b: i32) -> i32");
    assert!(add_i32.contains("bitcast<u32>") && add_i32.contains("0x80000000u"), "{add_i32}");
    let sub_i32 = helper_block(&wgsl, "fn sal_sub_i32(a: i32, b: i32) -> i32");
    assert!(sub_i32.contains("bitcast<u32>") && sub_i32.contains("0x80000000u"), "{sub_i32}");
    let neg_i32 = helper_block(&wgsl, "fn sal_neg_i32(a: i32) -> i32");
    assert!(neg_i32.contains("bitcast<u32>") && neg_i32.contains("0x80000000u"), "{neg_i32}");
    // Overflowing constant products are never folded: they still trap through the helper.
    assert!(wgsl.contains("sal_mul_i32(46341, 46341)"), "{wgsl}");
    assert!(wgsl.contains("sal_mul_i32(-2147483648, -1)"), "{wgsl}");
    assert!(wgsl.contains("acc = sal_mul_i32(acc, b);"), "{wgsl}");
    assert!(wgsl.contains("var<private> sal_fault: u32 = 0u;"), "{wgsl}");
}

#[test]
fn rem_i32_computes_truncating_remainder_without_percent_op() {
    let src = "\
function negRems(a: Int32, b: Int32) returns Int32
  effects none
do
  let r1: Int32 = (-17 as Int32) % (5 as Int32)
  let r2: Int32 = (17 as Int32) % (-5 as Int32)
  let r3: Int32 = (-17 as Int32) % (-5 as Int32)
  return r1 + r2 + r3 + (a % b)
end
";
    let wgsl = check_and_emit(src);
    let rem_i32 = helper_block(&wgsl, "fn sal_rem_i32(a: i32, b: i32) -> i32");
    assert!(!rem_i32.contains('%'), "sal_rem_i32 must not use `%` operator:\n{rem_i32}");
    assert!(rem_i32.contains("bitcast<u32>(a) == 0x80000000u && b == -1i"), "{rem_i32}");
    assert!(rem_i32.contains("let q: i32 = a / b;"), "{rem_i32}");
    assert!(rem_i32.contains("return a - q * b;"), "{rem_i32}");
    // SAL-MIR folds the constant remainders with truncating semantics; `a % b` uses the helper.
    assert!(wgsl.contains("let r1: i32 = -2;"), "{wgsl}");
    assert!(wgsl.contains("let r2: i32 = 2;"), "{wgsl}");
    assert!(wgsl.contains("let r3: i32 = -2;"), "{wgsl}");
    assert!(wgsl.contains("sal_rem_i32(a, b)"), "{wgsl}");
}

#[test]
fn emits_explicit_u_suffix_for_uint32_literals_above_i32_max() {
    let src = "\
record BoxU32
  v: UInt32
end
function takeU32(x: UInt32) returns UInt32
  effects none
do
  return x
end
function u32Literals(x: UInt32) returns UInt32
  effects none
do
  var uMax: UInt32 = 4294967295
  uMax = 2147483648
  let b: BoxU32 = BoxU32(v: 4294967295)
  let c: UInt32 = takeU32(4294967295)
  let d: UInt32 = 4294967295 as UInt32
  if (x == 4294967295) or (uMax < 2147483648)
    return 4294967295
  end
  return (b.v - c) + (d - 4294967295)
end
";
    let wgsl = check_and_emit(src);
    assert!(wgsl.contains("var uMax: u32 = 4294967295u;"), "{wgsl}");
    assert!(wgsl.contains("uMax = 2147483648u;"), "{wgsl}");
    assert!(wgsl.contains("BoxU32(4294967295u)"), "{wgsl}");
    assert!(wgsl.contains("takeU32(4294967295u)"), "{wgsl}");
    assert!(wgsl.contains("let d: u32 = 4294967295u;"), "{wgsl}");
    assert!(wgsl.contains("(x == 4294967295u)"), "{wgsl}");
    assert!(wgsl.contains("(uMax < 2147483648u)"), "{wgsl}");
    assert!(wgsl.contains("return 4294967295u;"), "{wgsl}");
    assert!(wgsl.contains("sal_sub_u32(d, 4294967295u)"), "{wgsl}");
    let stripped = wgsl.replace("4294967295u", "").replace("2147483648u", "");
    assert!(!stripped.contains("4294967295"), "found bare 4294967295 without `u`:\n{wgsl}");
}

#[test]
fn emits_sal_div_f32_for_float_division_and_preserves_nan_trap() {
    let src = "\
function nanTrap() returns Int32
  effects none
do
  let nan: Float32 = 0.0 / 0.0
  return nan as Int32
end
function pureDiv(a: Float32, b: Float32) returns Float32
  effects none
do
  return a / b
end
";
    let wgsl = check_and_emit(src);
    let div_f32 = helper_block(&wgsl, "fn sal_div_f32(a: f32, b: f32) -> f32");
    // Runtime bit patterns: Tint (Chrome WebGPU) rejects NaN / infinity const-expressions.
    assert!(div_f32.contains("bitcast<f32>((sign & 0u) | 0x7fc00000u)"), "{div_f32}");
    assert!(div_f32.contains("bitcast<f32>(sign | 0x7f800000u)"), "{div_f32}");
    assert!(!div_f32.contains("bitcast<f32>(0x"), "no const NaN / infinity in sal_div_f32:\n{div_f32}");
    // SAL-MIR folds `0.0 / 0.0` to the exact quiet-NaN bits; `a / b` still uses `sal_div_f32`.
    assert!(wgsl.contains("let nan: f32 = bitcast<f32>(0x7fc00000u);"), "{wgsl}");
    assert!(wgsl.contains("return sal_f32_to_i32(nan);"), "{wgsl}");
    assert!(wgsl.contains("return sal_div_f32(a, b);"), "{wgsl}");

    let pure_only = check_and_emit(
        "function divOnly(a: Float32, b: Float32) returns Float32\n  effects none\ndo\n  return a / b\nend\n",
    );
    assert!(pure_only.contains("fn sal_div_f32(a: f32, b: f32) -> f32"), "{pure_only}");
    assert!(!pure_only.contains("sal_fault"), "div-only f32 shader should not emit sal_fault:\n{pure_only}");
}

#[test]
fn emits_must_record_as_standard_wgsl_struct() {
    let src = "\
must record Handle
  id: UInt32
  tag: Int32
end
function passHandle(take h: Handle) returns Handle
  effects none
do
  return h
end
function makeHandle(id: UInt32) returns Handle
  effects none
do
  let h: Handle = Handle(tag: 7, id: id)
  return passHandle(take h)
end
";
    let wgsl = check_and_emit(src);
    assert!(wgsl.contains("struct Handle {\n    id: u32,\n    tag: i32,\n}"), "{wgsl}");
    assert!(wgsl.contains("fn passHandle(h: Handle) -> Handle {"), "{wgsl}");
    assert!(wgsl.contains("fn makeHandle(id: u32) -> Handle {"), "{wgsl}");
    assert!(wgsl.contains("return Handle(sal_argument1, sal_argument0);"), "{wgsl}");
}

#[test]
fn requires_emits_sal_fault_and_entry_check_without_checked_math() {
    let simple = check_and_emit(
        "\
function boundRequirePositive(v: Int32) returns Int32
  effects none
  requires v > 0
do
  return v
end
",
    );
    assert!(simple.contains("var<private> sal_fault: u32 = 0u;"), "{simple}");
    let fn_block = helper_block(&simple, "fn boundRequirePositive(v: i32) -> i32");
    assert!(
        fn_block.contains("    if (!((v > 0))) {\n        sal_fault = 1u;\n        return 0i;\n    }\n    return v;"),
        "{fn_block}",
    );

    let complex = check_and_emit(
        "\
unit Meters: Float32
record Vec2
  x: Float32
  y: Float32
end
function reqShortCircuit(n: Int32, d: Int32) returns Bool
  effects none
  requires (d != 0) and (n / d > 0)
do
  return true
end
function reqRecord(x: Float32) returns Vec2
  effects none
  requires x >= 0.0
do
  return Vec2(x: x, y: 0.0)
end
function reqArray(a: Array<Float32, 4>, ok: Bool) returns Array<Float32, 4>
  effects none
  requires ok
do
  return a
end
function reqUnit(m: Meters) returns Meters
  effects none
  requires (m as Float32) >= 0.0
do
  return m
end
",
    );
    let sc = helper_block(&complex, "fn reqShortCircuit(n: i32, d: i32) -> bool");
    assert!(sc.contains("var sal_temp0: bool = (d != 0);"), "{sc}");
    assert!(sc.contains("if (!(sal_temp0)) {\n        sal_fault = 1u;\n        return false;\n    }"), "{sc}");
    assert!(helper_block(&complex, "fn reqRecord(").contains("return Vec2();"), "{complex}");
    assert!(helper_block(&complex, "fn reqArray(").contains("return array<f32, 4>();"), "{complex}");
    assert!(helper_block(&complex, "fn reqUnit(").contains("return 0.0;"), "{complex}");
}

#[test]
fn ensures_checks_every_return_path_including_early_if_return() {
    let wgsl = check_and_emit(
        "\
function clampPositive(x: Int32) returns Int32
  effects none
  ensures result >= 0
do
  if x < 0
    return 0
  end
  return x
end
",
    );
    assert!(wgsl.contains("var<private> sal_fault: u32 = 0u;"), "{wgsl}");
    let fn_block = helper_block(&wgsl, "fn clampPositive(x: i32) -> i32");
    assert!(
        fn_block.contains(concat!(
            "        let sal_res: i32 = 0;\n",
            "        if (!((sal_res >= 0))) {\n",
            "            sal_fault = 1u;\n",
            "            return 0i;\n",
            "        }\n",
            "        return sal_res;\n",
        )),
        "{fn_block}",
    );
    assert!(
        fn_block.contains(concat!(
            "    let sal_res_1: i32 = x;\n",
            "    if (!((sal_res_1 >= 0))) {\n",
            "        sal_fault = 1u;\n",
            "        return 0i;\n",
            "    }\n",
            "    return sal_res_1;\n",
        )),
        "{fn_block}",
    );
}

#[test]
fn ensures_with_old_on_edit_record_snapshots_at_entry_and_checks_on_exit() {
    let wgsl = check_and_emit(
        "\
record Counter
  count: Int32
  total: Int32
end
function bumpCounter(edit state: Counter, delta: Int32, early: Bool) returns Unit
  effects none
  requires delta > 0
  ensures state.count == old(state.count) + delta
do
  state.count = state.count + delta
  if early
    return
  end
  state.total = state.total + delta
end
function swapSum(edit state: Counter, k: Int32) returns Int32
  effects none
  ensures state.count == old(state.count) + k
  ensures result == old(state.total) + state.count
do
  state.count = state.count + k
  return state.total + state.count
end
",
    );
    let bump = helper_block(&wgsl, "fn bumpCounter(state: ptr<function, Counter>, delta: i32, early: bool)");
    let req_at = bump.find("if (!((delta > 0)))").expect("requires check");
    let old_at = bump.find("let sal_old_0 = (*state).count;").expect("entry snapshot");
    let mut_at = bump.find("(*state).count = sal_add_i32((*state).count, delta);").expect("mutation");
    assert!(req_at < old_at && old_at < mut_at, "requires -> old snapshot -> body mutation:\n{bump}");
    assert_eq!(
        bump.matches("if (!(((*state).count == sal_add_i32(sal_old_0, delta))))").count(),
        2,
        "must check ensures on both early return and implicit void end:\n{bump}",
    );

    let swap = helper_block(&wgsl, "fn swapSum(state: ptr<function, Counter>, k: i32) -> i32");
    let old0 = swap.find("let sal_old_0 = (*state).count;").expect("sal_old_0");
    let old1 = swap.find("let sal_old_1 = (*state).total;").expect("sal_old_1");
    assert!(old0 < old1, "old snapshots must follow declaration order:\n{swap}");
    assert!(swap.contains("if (!((sal_res == sal_add_i32(sal_old_1, (*state).count))))"), "{swap}");
}

#[test]
fn pure_function_without_contracts_or_checked_math_omits_sal_fault() {
    let wgsl = check_and_emit(
        "\
function addF32(a: Float32, b: Float32) returns Float32
  effects none
do
  return a + b
end
function identityI32(v: Int32) returns Int32
  effects none
do
  return v
end
",
    );
    assert!(!wgsl.contains("sal_fault"), "pure contract-free shader must not emit sal_fault:\n{wgsl}");
}
