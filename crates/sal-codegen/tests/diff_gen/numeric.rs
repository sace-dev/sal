//! Deterministic seeded generators for exact hardware integer widths (`Int8`..`UInt64`, `Int`)
//! and exact base-10 `Decimal128` differential conformance programs.

use sal_core::numeric::{DEC_MAX_COEFF, Decimal128, IntWidth};
use std::cmp::Ordering;
use std::fmt::Write as _;

const ALL_WIDTHS: [IntWidth; 8] = [
    IntWidth::UInt8, IntWidth::Int8, IntWidth::UInt16, IntWidth::Int16,
    IntWidth::UInt32, IntWidth::Int32, IntWidth::UInt64, IntWidth::Int64,
];

struct SplitMix(u64);

impl SplitMix {
    const fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn pick(&mut self, bound: usize) -> usize {
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }
}

pub struct WidthProgram {
    pub name: String,
    pub width: IntWidth,
    pub source: String,
    pub expected: i64,
}

pub struct DecimalProgram {
    pub name: String,
    pub source: String,
    pub expected_mantissa: i64,
    pub expected_scale: i64,
    pub expected_lt_probe: i64,
}

const fn width_type_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::Int16 => "Int16",
        IntWidth::Int32 => "Int32",
        IntWidth::Int128 => "Int128",
        IntWidth::UInt128 => "UInt128",
        IntWidth::Int64 => "Int",
        IntWidth::UInt8 => "UInt8",
        IntWidth::UInt16 => "UInt16",
        IntWidth::UInt32 => "UInt32",
        IntWidth::UInt64 => "UInt64",
    }
}

fn pick_width_val(rng: &mut SplitMix, w: IntWidth, high_bit: bool) -> i128 {
    match w {
        IntWidth::UInt8 if high_bit => 128 + i128::from(rng.next_u64() % 128),
        IntWidth::UInt8 => 1 + i128::from(rng.next_u64() % 127),
        IntWidth::Int8 => -120 + i128::from(rng.next_u64() % 241),
        IntWidth::UInt16 if high_bit => 32_768 + i128::from(rng.next_u64() % 32_768),
        IntWidth::UInt16 => 1 + i128::from(rng.next_u64() % 32_000),
        IntWidth::Int16 => -30_000 + i128::from(rng.next_u64() % 60_001),
        IntWidth::UInt32 if high_bit => 2_147_483_648 + i128::from(rng.next_u64() % 2_000_000_000),
        IntWidth::UInt32 => 1 + i128::from(rng.next_u64() % 1_000_000_000),
        IntWidth::Int32 => -1_000_000_000 + i128::from(rng.next_u64() % 2_000_000_001),
        IntWidth::UInt64 | IntWidth::UInt128 => 1 + i128::from(rng.next_u64() % 1_000_000_000_000),
        IntWidth::Int64 | IntWidth::Int128 => -500_000_000_000 + i128::from(rng.next_u64() % 1_000_000_000_001),
    }
}

fn safe_arith_step(
    rng: &mut SplitMix,
    w: IntWidth,
    acc: i128,
    rhs: i128,
) -> (&'static str, i128, i128) {
    let div_rhs = if rhs == 0 || (w.is_signed() && rhs == -1) { 3 } else { rhs };
    let candidates: [(&'static str, i128, Result<i128, _>); 5] = [
        ("+", rhs, w.checked_add(acc, rhs)),
        ("-", rhs, w.checked_sub(acc, rhs)),
        ("*", rhs, w.checked_mul(acc, rhs)),
        ("/", div_rhs, w.checked_div(acc, div_rhs)),
        ("%", div_rhs, w.checked_rem(acc, div_rhs)),
    ];
    let start = rng.pick(candidates.len());
    for offset in 0..candidates.len() {
        let (sym, operand, res) = candidates[(start + offset) % candidates.len()];
        if let Ok(next_val) = res {
            return (sym, operand, next_val);
        }
    }
    ("/", 2, w.checked_div(acc, 2).expect("div by 2 in range"))
}

const fn eval_cmp(idx: usize, a: i128, b: i128) -> (&'static str, bool) {
    match idx % 6 {
        0 => ("==", a == b),
        1 => ("!=", a != b),
        2 => ("<", a < b),
        3 => ("<=", a <= b),
        4 => (">", a > b),
        _ => (">=", a >= b),
    }
}

fn emit_width_loop_and_return(
    out: &mut String,
    w: IntWidth,
    ty: &str,
    a: i128,
    mut acc: i128,
    iters: i128,
) -> i64 {
    let can_inc = (0..iters).try_fold(acc, |v, _| w.checked_add(v, 1)).is_ok();
    let step_op = if can_inc { "+" } else { "-" };
    let _ = writeln!(
        out,
        "  let mut i: {ty} = 0\n  while i < {iters}\n    acc = acc {step_op} 1\n    i = i + 1\n  end"
    );
    for _ in 0..iters {
        acc = if can_inc {
            w.checked_add(acc, 1).expect("loop add")
        } else {
            w.checked_sub(acc, 1).expect("loop sub")
        };
    }
    if w == IntWidth::UInt64 {
        let modulo = 1_000_000_007_i128;
        let _ = writeln!(
            out,
            "  let modVal: UInt64 = {modulo}\n  if a > modVal\n    acc = (acc % modVal) + 1\n  else\n    acc = acc % modVal\n  end\n  return acc as Int\nend"
        );
        let reduced = w.checked_rem(acc, modulo).expect("u64 rem");
        let final_u64 = if a > modulo { w.checked_add(reduced, 1).expect("u64 + 1") } else { reduced };
        return i64::try_from(IntWidth::Int64.narrow(final_u64).expect("narrow u64")).expect("i64");
    }
    assert!(IntWidth::can_widen(w, IntWidth::Int64));
    let widened = w.widen(IntWidth::Int64, acc).expect("lossless widen");
    let ret_expr = if w == IntWidth::Int64 { "acc" } else { "acc as Int" };
    let _ = writeln!(out, "  return {ret_expr}\nend");
    i64::try_from(widened).expect("widened i64")
}

pub fn generate_width_program(seed: u64) -> WidthProgram {
    let mut rng = SplitMix::new(seed.wrapping_mul(0x517C_C1B7_2722_0A95) ^ 0xA5A5_1234);
    let w = ALL_WIDTHS[usize::try_from(seed).unwrap_or(0) % ALL_WIDTHS.len()];
    let ty = width_type_name(w);
    let helper_div = i128::from(2 + (rng.next_u64() % 6));
    let mut out = format!(
        "function step(x: {ty}, y: {ty}) returns {ty}\n  effects none\ndo\n  if x > y\n    return x / {helper_div}\n  else\n    return y / {helper_div}\n  end\nend\n\nfunction entry() returns Int\n  effects none\ndo\n"
    );

    let high_bit = seed % 2 == 1;
    let a = if w == IntWidth::UInt64 && high_bit {
        let half = 5_000_000_000_000_000_000_i128 + i128::from(rng.next_u64() % 4_000_000_000_000);
        let _ = writeln!(out, "  let hi: UInt64 = {half}\n  let a: UInt64 = hi + hi");
        w.checked_add(half, half).expect("u64 high-bit sum")
    } else {
        let val = pick_width_val(&mut rng, w, high_bit);
        let _ = writeln!(out, "  let a: {ty} = {val}");
        val
    };
    let b = pick_width_val(&mut rng, w, !high_bit);
    let _ = writeln!(out, "  let b: {ty} = {b}\n  let mut acc: {ty} = step(a, b)");
    let mut acc = w.checked_div(if a > b { a } else { b }, helper_div).expect("step div");

    for idx in 0..3 {
        let raw_rhs = pick_width_val(&mut rng, w, idx == 1);
        let (op, operand, next_acc) = safe_arith_step(&mut rng, w, acc, raw_rhs);
        let _ = writeln!(out, "  let r{idx}: {ty} = {operand}\n  acc = acc {op} r{idx}");
        acc = next_acc;
    }

    let cmp_rhs = pick_width_val(&mut rng, w, true);
    let (cmp_op, cond_holds) = eval_cmp(rng.pick(6), acc, cmp_rhs);
    let _ = writeln!(
        out,
        "  let pivot: {ty} = {cmp_rhs}\n  if acc {cmp_op} pivot\n    acc = acc / 2\n  else\n    acc = acc % 7\n  end"
    );
    acc = if cond_holds {
        w.checked_div(acc, 2).expect("then div 2")
    } else {
        w.checked_rem(acc, 7).expect("else rem 7")
    };
    let iters = i128::from(1 + (rng.next_u64() % 4));
    let expected = emit_width_loop_and_return(&mut out, w, ty, a, acc, iters);
    WidthProgram { name: format!("width_{seed:02}_{ty}"), width: w, source: out, expected }
}

fn wrap_decimal_module(
    prelude: &str,
    compute_body: &str,
    mantissa_expr: &str,
    eq_body: &str,
    probe_expr: &str,
) -> String {
    format!(
        "{prelude}function compute() returns Decimal\n  effects none\ndo\n{compute_body}end\nfunction evalMantissa() returns Int\n  effects none\ndo\n  return {mantissa_expr}\nend\nfunction evalScale() returns Int\n  effects none\ndo\n  return decimalScale(compute())\nend\nfunction evalEq() returns Bool\n  effects none\ndo\n{eq_body}end\nfunction evalLt() returns Bool\n  effects none\ndo\n  return decimalLessThan(compute(), {probe_expr})\nend\n"
    )
}

fn build_canonical_decimal(seed: u64) -> Option<DecimalProgram> {
    match seed {
        0 => {
            let res = Decimal128::parse_str("0.1").expect("0.1")
                .checked_add(Decimal128::parse_str("0.2").expect("0.2")).expect("0.1+0.2");
            let probe = Decimal128::parse_str("0.31").expect("0.31");
            Some(DecimalProgram {
                name: "dec_00_exact_01_plus_02".to_string(),
                source: wrap_decimal_module(
                    "",
                    "  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  return a + b\n",
                    "decimalMantissa(compute())",
                    "  let r: Decimal = compute()\n  return decimalEquals(r, 0.3) and r == 0.30\n",
                    "0.31",
                ),
                expected_mantissa: i64::try_from(res.mantissa()).expect("i64"),
                expected_scale: i64::from(res.scale()),
                expected_lt_probe: i64::from(res.cmp_val(probe) == Ordering::Less),
            })
        }
        1 => {
            let res = Decimal128::parse_str("19.99").expect("19.99")
                .checked_mul(Decimal128::from_int(3)).expect("mul")
                .checked_add(Decimal128::parse_str("0.03").expect("0.03")).expect("add");
            let probe = Decimal128::parse_str("60.00").expect("60.00");
            Some(DecimalProgram {
                name: "dec_01_financial_total".to_string(),
                source: wrap_decimal_module(
                    "",
                    "  let sub: Decimal = 19.99 * 3\n  return sub + 0.03\n",
                    "decimalMantissa(compute())",
                    "  let r: Decimal = compute()\n  return decimalEquals(r, 60.00) and r == 60\n",
                    "60.00",
                ),
                expected_mantissa: i64::try_from(res.mantissa()).expect("i64"),
                expected_scale: i64::from(res.scale()),
                expected_lt_probe: i64::from(res.cmp_val(probe) == Ordering::Less),
            })
        }
        2 => {
            let max_d = Decimal128::from_scaled(DEC_MAX_COEFF, 0).expect("max");
            let res = max_d.checked_add(Decimal128::from_scaled(0, 1).expect("0.0")).expect("max+0");
            assert_eq!(res, max_d);
            let prelude = "function makeMax() returns Decimal\n  effects none\ndo\n  let n17: Decimal = decimalFromInt(99999999999999999)\n  let p17: Decimal = decimalFromInt(100000000000000000)\n  return decimalAdd(decimalMul(n17, p17), n17)\nend\n";
            Some(DecimalProgram {
                name: "dec_02_max_plus_zero_scale".to_string(),
                source: wrap_decimal_module(
                    prelude,
                    "  return decimalAdd(makeMax(), decimalFromScaled(0, 1))\n",
                    "decimalMantissa(decimalSub(compute(), makeMax()))",
                    "  let r: Decimal = compute()\n  let m: Decimal = makeMax()\n  return decimalEquals(r, m) and r == m\n",
                    "makeMax()",
                ),
                expected_mantissa: 0,
                expected_scale: i64::from(res.scale()),
                expected_lt_probe: 0,
            })
        }
        3 => {
            let res = Decimal128::from_scaled(1, 28).expect("1e-28")
                .checked_mul(Decimal128::from_scaled(10, 1).expect("1.0")).expect("1e-28*1.0");
            let probe = Decimal128::from_scaled(2, 28).expect("2e-28");
            Some(DecimalProgram {
                name: "dec_03_tiny_scale28_mul_one".to_string(),
                source: wrap_decimal_module(
                    "",
                    "  let tiny: Decimal = 0.0000000000000000000000000001\n  let one: Decimal = decimalFromScaled(10, 1)\n  return decimalMul(tiny, one)\n",
                    "decimalMantissa(compute())",
                    "  let r: Decimal = compute()\n  let exp: Decimal = decimalFromScaled(1, 28)\n  return decimalEquals(r, exp) and r == 0.0000000000000000000000000001\n",
                    "decimalFromScaled(2, 28)",
                ),
                expected_mantissa: i64::try_from(res.mantissa()).expect("i64"),
                expected_scale: i64::from(res.scale()),
                expected_lt_probe: i64::from(res.cmp_val(probe) == Ordering::Less),
            })
        }
        _ => None,
    }
}

fn pick_small_decimal(rng: &mut SplitMix) -> (i64, u8, Decimal128) {
    let raw = i64::try_from(rng.next_u64() % 40_001).unwrap_or(0) - 20_000;
    let mantissa = if rng.pick(4) == 0 { raw * 10 } else { raw };
    let scale = u8::try_from(rng.pick(6)).unwrap_or(0);
    (mantissa, scale, Decimal128::from_scaled(i128::from(mantissa), scale).expect("small decimal"))
}

pub fn generate_decimal_program(seed: u64) -> DecimalProgram {
    if let Some(canonical) = build_canonical_decimal(seed) {
        return canonical;
    }
    let mut rng = SplitMix::new(seed.wrapping_mul(0xD6E8_FEB8_6659_FD93) ^ 0x5A5A_7777);
    let (m0, s0, mut acc) = pick_small_decimal(&mut rng);
    let mut body = format!("  let mut acc: Decimal = decimalFromScaled({m0}, {s0})\n");

    for step in 0..4 {
        let (m, s, rhs) = pick_small_decimal(&mut rng);
        let _ = writeln!(body, "  let d{step}: Decimal = decimalFromScaled({m}, {s})");
        let next = match rng.pick(4) {
            0 => acc.checked_add(rhs).ok().map(|v| (format!("decimalAdd(acc, d{step})"), v)),
            1 => acc.checked_sub(rhs).ok().map(|v| (format!("decimalSub(acc, d{step})"), v)),
            2 if acc.mantissa().unsigned_abs() < 10_000_000
                && rhs.mantissa().unsigned_abs() < 10_000_000 =>
            {
                acc.checked_mul(rhs).ok().map(|v| (format!("decimalMul(acc, d{step})"), v))
            }
            _ => acc.checked_add(rhs.neg()).ok().map(|v| (format!("acc + -d{step}"), v)),
        };
        if let Some((expr, val)) = next && i64::try_from(val.mantissa()).is_ok() {
            let _ = writeln!(body, "  acc = {expr}");
            acc = val;
        } else {
            acc = acc.checked_add(Decimal128::from_int(1)).expect("fallback +1");
            let _ = writeln!(body, "  acc = decimalAdd(acc, decimalFromInt(1))");
        }
    }

    let (pm, ps, probe) = pick_small_decimal(&mut rng);
    let delta = Decimal128::from_scaled(5, 2).expect("0.05");
    let _ = writeln!(
        body,
        "  let cmpVal: Decimal = decimalFromScaled({pm}, {ps})\n  if decimalLessThan(acc, cmpVal)\n    acc = acc + 0.05\n  else\n    acc = acc - 0.05\n  end\n  return acc"
    );
    acc = if acc.cmp_val(probe) == Ordering::Less {
        acc.checked_add(delta).expect("branch add")
    } else {
        acc.checked_sub(delta).expect("branch sub")
    };

    let exp_m = i64::try_from(acc.mantissa()).expect("mantissa fits i64");
    let exp_s = i64::from(acc.scale());
    let (alt_m, alt_s) = if acc.scale() < 27 && exp_m.checked_mul(10).is_some() {
        (exp_m * 10, exp_s + 1)
    } else {
        (exp_m, exp_s)
    };
    let eq_body = format!(
        "  let r: Decimal = compute()\n  let e1: Decimal = decimalFromScaled({exp_m}, {exp_s})\n  let e2: Decimal = decimalFromScaled({alt_m}, {alt_s})\n  return decimalEquals(r, e1) and decimalEquals(r, e2) and r == e2\n"
    );
    DecimalProgram {
        name: format!("dec_{seed:02}"),
        source: wrap_decimal_module(
            "", &body, "decimalMantissa(compute())", &eq_body, &format!("decimalFromScaled({pm}, {ps})"),
        ),
        expected_mantissa: exp_m,
        expected_scale: exp_s,
        expected_lt_probe: i64::from(acc.cmp_val(probe) == Ordering::Less),
    }
}
