//! Self-contained `f64` WebAssembly kernels for the Tier 2 float intrinsics, after fdlibm
//! (Sun Microsystems, freely redistributable): Cody-Waite range reduction with a three-part
//! `pi / 2` (exact to ~1 ulp for `|x| < 2^20 * pi / 2`; larger finite arguments stay finite but
//! lose accuracy), `ln 2` splitting for `exp` / `ln`, the fdlibm minimax polynomials, and the
//! C99 special cases (NaN, signed zeros, infinities). `pow(x, y)` is `exp(y * ln |x|)` with the
//! sign and domain rules of C99, accurate to `~|y ln x| * 2^-53` (below `1e-13` wherever the
//! result is finite). No kernel imports anything or touches linear memory.

use super::{EXP, LN, SINCOS};
use crate::wasm::encode::{CodeBuf, RawFuncBody, ValType};

const ADD: u8 = 0xA0;
const SUB: u8 = 0xA1;
const MUL: u8 = 0xA2;
const DIV: u8 = 0xA3;
const ABS: u8 = 0x99;
const NEG: u8 = 0x9A;
const FLOOR: u8 = 0x9C;
const TRUNC: u8 = 0x9D;
const NEAREST: u8 = 0x9E;
const COPYSIGN: u8 = 0xA6;
const EQ: u8 = 0x61;
const NE: u8 = 0x62;
const LT: u8 = 0x63;
const GT: u8 = 0x64;
const LE: u8 = 0x65;
const GE: u8 = 0x66;
const SELECT: u8 = 0x1B;
const I32_EQZ: u8 = 0x45;
const I32_ADD: u8 = 0x6A;
const I32_AND: u8 = 0x71;
const I32_OR: u8 = 0x72;
const I32_TRUNC_F64: u8 = 0xAA;
const I64_TRUNC_F64: u8 = 0xB0;
const I64_ADD: u8 = 0x7C;
const I64_SUB: u8 = 0x7D;
const I64_AND: u8 = 0x83;
const I64_OR: u8 = 0x84;
const I64_SHL: u8 = 0x86;
const I64_SHR_S: u8 = 0x87;
const I64_SHR_U: u8 = 0x88;
const F64_CONVERT_I64: u8 = 0xB9;
const I64_REINTERPRET: u8 = 0xBD;
const F64_REINTERPRET: u8 = 0xBF;
const PI: f64 = std::f64::consts::PI;
const PI_LO: f64 = 1.224_646_799_147_353_2e-16;
const PIO2: f64 = std::f64::consts::FRAC_PI_2;
const LN2_HI: f64 = 0.693_147_180_369_123_8;
const LN2_LO: f64 = 1.908_214_929_270_587_7e-10;

/// A function body under construction: parameters first, then `locals` in order.
struct Asm {
    c: CodeBuf,
    locals: Vec<(u32, ValType)>,
}

impl Asm {
    fn new(locals: &[ValType]) -> Self {
        Self { c: CodeBuf::new(), locals: locals.iter().map(|&t| (1, t)).collect() }
    }

    fn k(&mut self, v: f64) -> &mut Self {
        self.c.f64_const(v);
        self
    }

    fn get(&mut self, i: u32) -> &mut Self {
        self.c.local_get(i);
        self
    }

    fn set(&mut self, i: u32) -> &mut Self {
        self.c.local_set(i);
        self
    }

    fn op(&mut self, o: u8) -> &mut Self {
        self.c.op(o);
        self
    }

    fn i32k(&mut self, v: i32) -> &mut Self {
        self.c.i32_const(v);
        self
    }

    fn i64k(&mut self, v: i64) -> &mut Self {
        self.c.i64_const(v);
        self
    }

    /// `c[0] + z * (c[1] + z * (... + z * c[n-1]))` with `z` in local `z`.
    fn horner(&mut self, z: u32, coeffs: &[f64]) -> &mut Self {
        let Some((&last, rest)) = coeffs.split_last() else { return self };
        self.k(last);
        for &c in rest.iter().rev() {
            self.get(z).op(MUL).k(c).op(ADD);
        }
        self
    }

    /// `if (cond on the stack) { <then>; return <value> }`.
    fn return_if(&mut self, value: impl FnOnce(&mut Self)) -> &mut Self {
        self.c.if_void();
        value(self);
        self.c.ret();
        self.c.end();
        self
    }

    /// `if (local x is NaN) return local x + local y`.
    fn nan_guard(&mut self, x: u32, y: Option<u32>) -> &mut Self {
        self.get(x).get(x).op(NE);
        if let Some(y) = y {
            self.get(y).get(y).op(NE).op(I32_OR);
        }
        self.return_if(|a| {
            a.get(x);
            if let Some(y) = y {
                a.get(y).op(ADD);
            }
        })
    }

    /// Pushes `2^e` for the `i64` exponent `e` on the stack (`-1022 <= e <= 1023`).
    fn pow2(&mut self) -> &mut Self {
        self.i64k(1023).op(I64_ADD).i64k(52).op(I64_SHL).op(F64_REINTERPRET)
    }

    fn finish(self) -> RawFuncBody {
        RawFuncBody { locals: self.locals, code: self.c }
    }
}

const S: [f64; 6] = [
    -0.166_666_666_666_666_32, 0.008_333_333_333_322_49, -0.000_198_412_698_298_579_5,
    2.755_731_370_707_006_8e-06, -2.505_076_025_340_686_3e-08, 1.589_690_995_211_55e-10,
];

const C: [f64; 6] = [
    0.041_666_666_666_666_6, -0.001_388_888_888_887_411, 2.480_158_728_947_673e-05,
    -2.755_731_435_139_066_3e-07, 2.087_572_321_298_175e-09, -1.135_964_755_778_819_5e-11,
];

// @sace-calls new
// @sace-calls k
// @sace-calls get
// @sace-calls set
// @sace-calls op
// @sace-calls i32k
// @sace-calls i64k
// @sace-calls horner
// @sace-calls return_if
// @sace-calls finish
/// `(x, off) -> f64`: `sin(x)` for `off = 0`, `cos(x)` for `off = 1` (quadrant `k + off`).
pub(super) fn sincos() -> RawFuncBody {
    let (x, off, k, r, z, s, cc, q, hz, w) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
    use ValType::{F64, I32};
    let mut a = Asm::new(&[F64, F64, F64, F64, F64, I32, F64, F64]);
    a.get(x).op(ABS).k(f64::INFINITY).op(LT).op(I32_EQZ).return_if(|a| {
        a.get(x).get(x).op(SUB);
    });
    a.get(x).k(std::f64::consts::FRAC_2_PI).op(MUL).op(NEAREST).set(k);
    a.get(x).get(k).k(1.570_796_326_734_125_6).op(MUL).op(SUB);
    a.get(k).k(6.077_100_506_303_966e-11).op(MUL).op(SUB);
    a.get(k).k(2.022_266_248_711_166_5e-21).op(MUL).op(SUB).set(r);
    // Only a finite `|x| >= 2^52` can leave a reduced argument this far out: keep it bounded.
    a.get(r).op(ABS).k(1.0).op(LE).op(I32_EQZ);
    a.c.if_void();
    a.k(0.0).set(r);
    a.c.end();
    a.get(k).get(k).k(0.25).op(MUL).op(FLOOR).k(4.0).op(MUL).op(SUB).op(I32_TRUNC_F64);
    a.get(off).op(I32_ADD).i32k(3).op(I32_AND).set(q);
    a.get(r).get(r).op(MUL).set(z);
    a.get(r).get(r).get(z).op(MUL).horner(z, &S).op(MUL).op(ADD).set(s);
    a.get(z).k(0.5).op(MUL).set(hz).k(1.0).get(hz).op(SUB).set(w);
    a.get(w).k(1.0).get(w).op(SUB).get(hz).op(SUB).get(z).get(z).horner(z, &C).op(MUL).op(MUL).op(ADD).op(ADD).set(cc);
    a.get(cc).get(s).get(q).i32k(1).op(I32_AND).op(SELECT).set(s);
    a.get(s).op(NEG).get(s).get(q).i32k(2).op(I32_AND).op(SELECT);
    a.finish()
}

/// `(x) -> f64`: `sin(x) / cos(x)`.
pub(super) fn tan() -> RawFuncBody {
    let mut a = Asm::new(&[]);
    a.get(0).i32k(0);
    a.c.call_internal(SINCOS);
    a.get(0).i32k(1);
    a.c.call_internal(SINCOS);
    a.op(DIV);
    a.finish()
}

// @sace-calls nan_guard
// @sace-calls pow2
/// `(x) -> f64`: `e^x` via `x = k ln 2 + r` and the fdlibm `exp` remez polynomial.
pub(super) fn exp() -> RawFuncBody {
    let (x, k, hi, lo, r, z, c, y, ki) = (0, 1, 2, 3, 4, 5, 6, 7, 8);
    use ValType::{F64, I64};
    let mut a = Asm::new(&[F64, F64, F64, F64, F64, F64, F64, I64]);
    a.nan_guard(x, None);
    a.get(x).k(709.782_712_893_384).op(GT).return_if(|a| {
        a.k(f64::INFINITY);
    });
    a.get(x).k(-745.133_219_101_941_1).op(LT).return_if(|a| {
        a.k(0.0);
    });
    a.get(x).k(std::f64::consts::LOG2_E).op(MUL).op(NEAREST).set(k);
    a.get(x).get(k).k(LN2_HI).op(MUL).op(SUB).set(hi);
    a.get(k).k(LN2_LO).op(MUL).set(lo);
    a.get(hi).get(lo).op(SUB).set(r);
    a.get(r).get(r).op(MUL).set(z);
    let p = [
        0.166_666_666_666_666_02, -0.002_777_777_777_701_559_3, 6.613_756_321_437_934e-05,
        -1.653_390_220_546_525_2e-06, 4.138_136_797_057_238_5e-08,
    ];
    a.get(r).get(z).horner(z, &p).op(MUL).op(SUB).set(c);
    a.k(1.0).get(lo).get(r).get(c).op(MUL).k(2.0).get(c).op(SUB).op(DIV).op(SUB).get(hi).op(SUB).op(SUB).set(y);
    // `2^k` as `2^(k >> 1) * 2^(k - (k >> 1))`, both factors normal for `-1076 <= k <= 1024`.
    a.get(k).op(I64_TRUNC_F64).set(ki);
    a.get(y).get(ki).i64k(1).op(I64_SHR_S).pow2().op(MUL);
    a.get(ki).get(ki).i64k(1).op(I64_SHR_S).op(I64_SUB).pow2().op(MUL);
    a.finish()
}

/// `(x) -> f64`: natural logarithm via `x = 2^k m`, `sqrt(2)/2 < m <= sqrt(2)`, and the fdlibm
/// `log` polynomial in `s = f / (2 + f)`.
pub(super) fn ln() -> RawFuncBody {
    let (x, k, bits, m, f, s, z, w, r, hfsq) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
    use ValType::{F64, I64};
    let mut a = Asm::new(&[F64, I64, F64, F64, F64, F64, F64, F64, F64]);
    a.get(x).get(x).op(NE).get(x).k(0.0).op(LT).op(I32_OR).return_if(|a| {
        a.k(f64::NAN);
    });
    a.get(x).k(0.0).op(EQ).return_if(|a| {
        a.k(f64::NEG_INFINITY);
    });
    a.get(x).k(f64::INFINITY).op(EQ).return_if(|a| {
        a.get(x);
    });
    a.k(0.0).set(k);
    a.get(x).k(f64::MIN_POSITIVE).op(LT);
    a.c.if_void();
    a.get(x).k(18_014_398_509_481_984.0).op(MUL).set(x).k(-54.0).set(k);
    a.c.end();
    a.get(x).op(I64_REINTERPRET).set(bits);
    a.get(k).get(bits).i64k(52).op(I64_SHR_U).i64k(1023).op(I64_SUB).op(F64_CONVERT_I64).op(ADD).set(k);
    a.get(bits).i64k(0x000F_FFFF_FFFF_FFFF).op(I64_AND).i64k(0x3FF0_0000_0000_0000).op(I64_OR).op(F64_REINTERPRET).set(m);
    a.get(m).k(std::f64::consts::SQRT_2).op(GT);
    a.c.if_void();
    a.get(m).k(0.5).op(MUL).set(m).get(k).k(1.0).op(ADD).set(k);
    a.c.end();
    a.get(m).k(1.0).op(SUB).set(f);
    a.get(f).k(2.0).get(f).op(ADD).op(DIV).set(s);
    a.get(s).get(s).op(MUL).set(z).get(z).get(z).op(MUL).set(w);
    let odd = [0.666_666_666_666_673_5, 0.285_714_287_436_623_9, 0.181_835_721_616_180_5, 0.147_981_986_051_165_86];
    let even = [0.399_999_999_994_094_2, 0.222_221_984_321_497_84, 0.153_138_376_992_093_73];
    a.get(z).horner(w, &odd).op(MUL).get(w).horner(w, &even).op(MUL).op(ADD).set(r);
    a.k(0.5).get(f).op(MUL).get(f).op(MUL).set(hfsq);
    a.get(k).k(LN2_HI).op(MUL);
    a.get(hfsq).get(s).get(hfsq).get(r).op(ADD).op(MUL).get(k).k(LN2_LO).op(MUL).op(ADD).op(SUB).get(f).op(SUB);
    a.op(SUB);
    a.finish()
}

const AT_EVEN: [f64; 6] = [
    0.333_333_333_333_329_3, 0.142_857_142_725_034_66, 0.090_908_871_334_365_07,
    0.066_610_731_373_875_31, 0.049_768_779_946_159_324, 0.016_285_820_115_365_782,
];

const AT_ODD: [f64; 5] = [
    -0.199_999_999_998_764_83, -0.111_111_104_054_623_56, -0.076_918_762_050_448_3,
    -0.058_335_701_337_905_735, -0.036_531_572_744_216_916,
];

// @sace-calls atan_core
/// `(y, x) -> f64`: the C99 `atan2` special cases, then the fdlibm `atan` of `|y / x|` folded into
/// the right quadrant.
pub(super) fn atan2() -> RawFuncBody {
    let (y, x, t, red, z, w, q, hi, lo, at) = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9);
    use ValType::{F64, I32};
    let mut a = Asm::new(&[F64, I32, F64, F64, F64, F64, F64, F64]);
    a.nan_guard(y, Some(x));
    a.get(y).k(0.0).op(EQ);
    a.c.if_void();
    a.k(1.0).get(x).op(COPYSIGN).k(0.0).op(GT).return_if(|a| {
        a.get(y);
    });
    a.k(PI).get(y).op(COPYSIGN);
    a.c.ret();
    a.c.end();
    a.get(x).k(0.0).op(EQ).return_if(|a| {
        a.k(PIO2).get(y).op(COPYSIGN);
    });
    a.get(x).op(ABS).k(f64::INFINITY).op(EQ);
    a.c.if_void();
    a.get(y).op(ABS).k(f64::INFINITY).op(EQ).return_if(|a| {
        a.k(std::f64::consts::FRAC_PI_4).k(3.0 * std::f64::consts::FRAC_PI_4).get(x).k(0.0).op(GT).op(SELECT).get(y).op(COPYSIGN);
    });
    a.k(0.0).k(PI).get(x).k(0.0).op(GT).op(SELECT).get(y).op(COPYSIGN);
    a.c.ret();
    a.c.end();
    a.get(y).op(ABS).k(f64::INFINITY).op(EQ).return_if(|a| {
        a.k(PIO2).get(y).op(COPYSIGN);
    });
    a.get(y).get(x).op(DIV).op(ABS).set(t);
    atan_core(&mut a, [t, red, z, w, q, hi, lo, at]);
    a.get(at).k(PI).get(at).k(PI_LO).op(SUB).op(SUB).get(x).k(0.0).op(GT).op(SELECT).get(y).op(COPYSIGN);
    a.finish()
}

/// One fdlibm atan argument class: upper bound, reduction, `atan` hi/lo of its centre.
type AtanClass = (f64, fn(&mut Asm, u32), f64, f64);

/// `at = atan(t)` for `t >= 0` (fdlibm's argument classes `7/16`, `11/16`, `19/16`, `39/16`).
fn atan_core(a: &mut Asm, [t, red, z, w, q, hi, lo, at]: [u32; 8]) {
    let classes: [AtanClass; 4] = [
        (11.0 / 16.0, |a, t| { a.k(2.0).get(t).op(MUL).k(1.0).op(SUB).k(2.0).get(t).op(ADD).op(DIV).set(t); }, 0.463_647_609_000_806_1, 2.269_877_745_296_168_7e-17),
        (19.0 / 16.0, |a, t| { a.get(t).k(1.0).op(SUB).get(t).k(1.0).op(ADD).op(DIV).set(t); }, std::f64::consts::FRAC_PI_4, 3.061_616_997_868_383e-17),
        (39.0 / 16.0, |a, t| { a.get(t).k(1.5).op(SUB).k(1.0).k(1.5).get(t).op(MUL).op(ADD).op(DIV).set(t); }, 0.982_793_723_247_329, 1.390_331_103_123_099_8e-17),
        (f64::INFINITY, |a, t| { a.k(-1.0).get(t).op(DIV).set(t); }, PIO2, 6.123_233_995_736_766e-17),
    ];
    a.k(0.0).set(hi).k(0.0).set(lo).i32k(0).set(red);
    a.get(t).k(7.0 / 16.0).op(GE);
    a.c.if_void();
    a.i32k(1).set(red);
    for (bound, reduce, h, l) in classes {
        if bound.is_finite() {
            a.get(t).k(bound).op(LT);
            a.c.if_void();
        }
        reduce(a, t);
        a.k(h).set(hi).k(l).set(lo);
        if bound.is_finite() {
            a.c.else_();
        }
    }
    for _ in 0..4 {
        a.c.end();
    }
    a.get(t).get(t).op(MUL).set(z).get(z).get(z).op(MUL).set(w);
    a.get(z).horner(w, &AT_EVEN).op(MUL).get(w).horner(w, &AT_ODD).op(MUL).op(ADD).get(t).op(MUL).set(q);
    a.get(hi).get(q).get(lo).op(SUB).get(t).op(SUB).op(SUB);
    a.get(t).get(q).op(SUB);
    a.get(red).op(SELECT).set(at);
}

/// `(x, y) -> f64`: C99 `pow` as `sign * exp(y * ln |x|)`.
pub(super) fn pow() -> RawFuncBody {
    let (x, y, ax, sign) = (0, 1, 2, 3);
    let mut a = Asm::new(&[ValType::F64, ValType::F64]);
    a.get(y).k(0.0).op(EQ).return_if(|a| {
        a.k(1.0);
    });
    a.get(x).k(1.0).op(EQ).return_if(|a| {
        a.k(1.0);
    });
    a.nan_guard(x, Some(y));
    a.k(1.0).set(sign).get(x).op(ABS).set(ax);
    a.get(ax).k(1.0).op(EQ).get(y).op(ABS).k(f64::INFINITY).op(EQ).op(I32_AND).return_if(|a| {
        a.k(1.0);
    });
    a.k(1.0).get(x).op(COPYSIGN).k(0.0).op(LT);
    a.c.if_void();
    a.get(y).op(TRUNC).get(y).op(NE).get(x).k(0.0).op(LT).op(I32_AND).return_if(|a| {
        a.k(f64::NAN);
    });
    a.get(y).op(TRUNC).get(y).op(EQ).get(y).op(ABS).k(9_007_199_254_740_992.0).op(LT).op(I32_AND);
    a.get(y).k(0.5).op(MUL).op(TRUNC).get(y).k(0.5).op(MUL).op(NE).op(I32_AND);
    a.c.if_void();
    a.k(-1.0).set(sign);
    a.c.end();
    a.c.end();
    a.get(sign).get(y).get(ax);
    a.c.call_internal(LN);
    a.op(MUL);
    a.c.call_internal(EXP);
    a.op(MUL);
    a.finish()
}
