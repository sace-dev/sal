//! Exact-width integer, Float32/Float64, and Decimal128 SAL program generators.

use crate::bigdec::BigDec;
use crate::rng::Rng;
use sal_core::numeric::IntWidth;
use std::cmp::Ordering;
use std::fmt::Write as _;

const WIDTHS: [IntWidth; 8] = [
    IntWidth::Int8,
    IntWidth::UInt8,
    IntWidth::Int16,
    IntWidth::UInt16,
    IntWidth::Int32,
    IntWidth::UInt32,
    IntWidth::Int64,
    IntWidth::UInt64,
];

pub struct WidthCase {
    pub seed: u64,
    pub source: String,
    pub expected: Option<i64>,
}

const fn width_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::UInt8 => "UInt8",
        IntWidth::Int16 => "Int16",
        IntWidth::UInt16 => "UInt16",
        IntWidth::Int32 => "Int32",
        IntWidth::UInt32 => "UInt32",
        IntWidth::Int64 => "Int",
        IntWidth::Int128 => "Int128",
        IntWidth::UInt64 => "UInt64",
        IntWidth::UInt128 => "UInt128",
    }
}

fn pick_width_operand(rng: &mut Rng, w: IntWidth, high_bit: bool) -> i128 {
    match w {
        IntWidth::Int8 => i128::from(rng.range_i64(-120, 120)),
        IntWidth::UInt8 if high_bit => i128::from(rng.range_i64(128, 255)),
        IntWidth::UInt8 => i128::from(rng.range_i64(1, 127)),
        IntWidth::Int16 => i128::from(rng.range_i64(-30_000, 30_000)),
        IntWidth::UInt16 if high_bit => i128::from(rng.range_i64(32_768, 65_535)),
        IntWidth::UInt16 => i128::from(rng.range_i64(1, 32_000)),
        IntWidth::Int32 => i128::from(rng.range_i64(-1_000_000_000, 1_000_000_000)),
        IntWidth::UInt32 if high_bit => i128::from(rng.range_i64(2_147_483_648, 4_000_000_000)),
        IntWidth::UInt32 => i128::from(rng.range_i64(1, 1_000_000_000)),
        IntWidth::Int64 => i128::from(rng.range_i64(-500_000_000, 500_000_000)),
        IntWidth::Int128 => i128::from(rng.range_i64(-500_000_000, 500_000_000)),
        IntWidth::UInt64 => i128::from(rng.range_i64(1, 500_000_000_000)),
        IntWidth::UInt128 => i128::from(rng.range_i64(1, 500_000_000_000)),
    }
}

pub fn generate_width_case(rng: &mut Rng, seed: u64) -> WidthCase {
    let w = WIDTHS[rng.range(WIDTHS.len())];
    let ty = width_name(w);
    let div_by = i128::from(rng.range_i64(2, 9));
    let mut out = format!(
        "function pickDiv(x: {ty}, y: {ty}) returns {ty}\n  effects none\ndo\n  if x > y\n    return x / {div_by}\n  else\n    return y / {div_by}\n  end\nend\n\nfunction entry() returns Int\n  effects none\ndo\n"
    );
    let hi = rng.next_bool();
    let a = if w == IntWidth::UInt64 && hi {
        let half = 5_000_000_000_000_000_000_i128 + i128::from(rng.range_i64(0, 9_000_000));
        let _ = writeln!(out, "  let h: UInt64 = {half}\n  let a: UInt64 = h + h");
        w.checked_add(half, half).unwrap_or(half)
    } else {
        let v = pick_width_operand(rng, w, hi);
        let _ = writeln!(out, "  let a: {ty} = {v}");
        v
    };
    let b = pick_width_operand(rng, w, !hi);
    let _ = writeln!(
        out,
        "  let b: {ty} = {b}\n  let mut acc: {ty} = pickDiv(a, b)"
    );
    let mut cur = w.checked_div(a.max(b), div_by).ok();

    let trap_mode = rng.range(5) == 0;
    for step in 0..3 {
        let rhs = pick_width_operand(rng, w, step == 1);
        let op_idx = rng.range(5);
        let safe_div = if rhs == 0 || (w.is_signed() && rhs == -1) { 3 } else { rhs };
        let (sym, operand, next_val) = match op_idx {
            0 => ("+", rhs, cur.and_then(|v| w.checked_add(v, rhs).ok())),
            1 => ("-", rhs, cur.and_then(|v| w.checked_sub(v, rhs).ok())),
            2 => ("*", rhs, cur.and_then(|v| w.checked_mul(v, rhs).ok())),
            3 => ("/", safe_div, cur.and_then(|v| w.checked_div(v, safe_div).ok())),
            _ => ("%", safe_div, cur.and_then(|v| w.checked_rem(v, safe_div).ok())),
        };
        if next_val.is_some() || trap_mode {
            let _ = writeln!(out, "  let r{step}: {ty} = {operand}\n  acc = acc {sym} r{step}");
            cur = next_val;
        } else if let Some(v) = cur {
            let safe = w.checked_div(v, 2).ok();
            let _ = writeln!(out, "  acc = acc / 2");
            cur = safe;
        }
    }
    let expected = if w == IntWidth::UInt64 {
        let m = 1_000_000_007_i128;
        let _ = writeln!(out, "  let mv: UInt64 = {m}\n  acc = acc % mv\n  return acc as Int\nend");
        cur.and_then(|v| w.checked_rem(v, m).ok())
            .and_then(|v| i64::try_from(v).ok())
    } else {
        let ret = if w == IntWidth::Int64 { "acc" } else { "acc as Int" };
        let _ = writeln!(out, "  return {ret}\nend");
        cur.and_then(|v| i64::try_from(v).ok())
    };
    WidthCase { seed, source: out, expected }
}

pub struct FloatCase {
    pub seed: u64,
    pub source: String,
    pub expected_bits: u64,
}

pub fn generate_float_case(rng: &mut Rng, seed: u64) -> FloatCase {
    let f32_a = f32::from(i16::try_from(rng.range_i64(-100, 100)).unwrap_or(1)) * 0.25_f32;
    let f32_b = f32::from(i16::try_from(rng.range_i64(1, 50)).unwrap_or(2)) * 0.5_f32;
    let f64_c = f64::from(i32::try_from(rng.range_i64(-200, 200)).unwrap_or(1)) * 0.125_f64;
    let f32_sum = (f32_a + f32_b) * 0.5_f32;
    let wide = f64::from(f32_sum);
    let combined = if wide > f64_c {
        (wide - f64_c) * 2.0_f64
    } else {
        (wide + f64_c) * 0.5_f64
    };
    let source = format!(
        "record PairF\n  x: Float32\n  y: Float64\nend\n\n\
         function blendF(p: PairF) returns Float64\n  effects none\ndo\n  let w: Float64 = p.x as Float64\n  if w > p.y\n    return (w - p.y) * 2.0\n  else\n    return (w + p.y) * 0.5\n  end\nend\n\n\
         function entryFloat() returns Float64\n  effects none\ndo\n  let a: Float32 = {f32_a:?}\n  let b: Float32 = {f32_b:?}\n  let s: Float32 = (a + b) * 0.5\n  let p = PairF(x: s, y: {f64_c:?})\n  return blendF(p)\nend\n"
    );
    FloatCase { seed, source, expected_bits: combined.to_bits() }
}

pub struct DecimalCase {
    pub seed: u64,
    pub source: String,
    pub expected_mantissa: i64,
    pub expected_scale: i64,
    pub expected_lt: i64,
}

pub fn generate_decimal_case(rng: &mut Rng, seed: u64) -> DecimalCase {
    let m0 = rng.range_i64(-20_000, 20_000);
    let s0 = u8::try_from(rng.range(6)).unwrap_or(0);
    let mut acc = BigDec::from_i128_scaled(i128::from(m0), u32::from(s0));
    let mut body = format!("  let mut acc: Decimal = decimalFromScaled({m0}, {s0})\n");
    for step in 0..4 {
        let m = rng.range_i64(-15_000, 15_000);
        let s = u8::try_from(rng.range(5)).unwrap_or(0);
        let rhs = BigDec::from_i128_scaled(i128::from(m), u32::from(s));
        let _ = writeln!(body, "  let d{step}: Decimal = decimalFromScaled({m}, {s})");
        let (expr, cand) = match rng.range(4) {
            0 => (format!("acc + d{step}"), acc.add(&rhs)),
            1 => (format!("acc - d{step}"), acc.sub(&rhs)),
            2 => (format!("decimalMul(acc, d{step})"), acc.mul(&rhs)),
            _ => (format!("acc + (-d{step})"), acc.add(&rhs.neg())),
        };
        if let Ok((cm, _)) = cand.to_checked_dec128()
            && i64::try_from(cm).is_ok()
        {
            let _ = writeln!(body, "  acc = {expr}");
            acc = cand;
        } else {
            let one = BigDec::from_i128_scaled(1, 0);
            acc = acc.add(&one);
            let _ = writeln!(body, "  acc = decimalAdd(acc, decimalFromInt(1))");
        }
    }
    let pm = rng.range_i64(-10_000, 10_000);
    let ps = u8::try_from(rng.range(4)).unwrap_or(0);
    let probe = BigDec::from_i128_scaled(i128::from(pm), u32::from(ps));
    let delta = BigDec::from_i128_scaled(25, 2);
    let _ = writeln!(
        body,
        "  let probe: Decimal = decimalFromScaled({pm}, {ps})\n  if decimalLessThan(acc, probe)\n    acc = acc + 0.25\n  else\n    acc = acc - 0.25\n  end\n  return acc"
    );
    acc = if acc.cmp_val(&probe) == Ordering::Less {
        acc.add(&delta)
    } else {
        acc.sub(&delta)
    };
    let (exp_m128, exp_s8) = acc.to_checked_dec128().unwrap_or((0, 0));
    let expected_mantissa = i64::try_from(exp_m128).unwrap_or(0);
    let expected_scale = i64::from(exp_s8);
    let expected_lt = i64::from(acc.cmp_val(&probe) == Ordering::Less);
    let source = format!(
        "function compute() returns Decimal\n  effects none\ndo\n{body}end\n\
         function evalMantissa() returns Int\n  effects none\ndo\n  return decimalMantissa(compute())\nend\n\
         function evalScale() returns Int\n  effects none\ndo\n  return decimalScale(compute())\nend\n\
         function evalEq() returns Bool\n  effects none\ndo\n  let r: Decimal = compute()\n  let e: Decimal = decimalFromScaled({expected_mantissa}, {expected_scale})\n  return decimalEquals(r, e) and r == e\nend\n\
         function evalLt() returns Bool\n  effects none\ndo\n  return decimalLessThan(compute(), decimalFromScaled({pm}, {ps}))\nend\n"
    );
    DecimalCase { seed, source, expected_mantissa, expected_scale, expected_lt }
}
