#include <stdlib.h>
static inline SalDecimal sal_dec_mk_wide(bool neg, SalU256 mag, uint32_t scale) {
    if ((mag.w[0] | mag.w[1] | mag.w[2] | mag.w[3]) == 0ULL) return (SalDecimal){ 0, 0 };
    while (scale > 0U) {
        uint64_t rem = 0; SalU256 q = sal_u256_div_rem_10(mag, &rem);
        if (rem != 0ULL) break;
        mag = q; scale--;
    }
    if (scale > 28U || mag.w[2] != 0ULL || mag.w[3] != 0ULL) SAL_DEC_TRAP(1);
    sal_u128 m = ((sal_u128)mag.w[1] << 64) | (sal_u128)mag.w[0];
    sal_u128 max_c = ((sal_u128)542101086242752ULL << 64) | 4003012203950112767ULL;
    if (m > max_c) SAL_DEC_TRAP(1);
    return (SalDecimal){ neg ? -(sal_i128)m : (sal_i128)m, (uint8_t)scale };
}
static inline SalDecimal sal_dec_lit(bool neg, uint64_t hi, uint64_t lo, uint8_t scale) {
    sal_u128 m = ((sal_u128)hi << 64) | (sal_u128)lo;
    return (SalDecimal){ neg ? -(sal_i128)m : (sal_i128)m, scale };
}
static inline SalDecimal sal_dec_from_i64(int64_t v) { return (SalDecimal){ (sal_i128)v, 0 }; }
static inline SalDecimal sal_dec_from_u64(uint64_t v) { return (SalDecimal){ (sal_i128)v, 0 }; }
static inline SalDecimal sal_dec_from_scaled(int64_t m, int64_t s) {
    if (s < 0 || s > 28) SAL_DEC_TRAP(3);
    return (SalDecimal){ (sal_i128)m, (uint8_t)s };
}
static inline SalDecimal sal_dec_neg(SalDecimal a) { return (SalDecimal){ -a.mantissa, a.scale }; }
static inline SalDecimal sal_dec_add(SalDecimal a, SalDecimal b) {
    uint8_t ts = a.scale > b.scale ? a.scale : b.scale;
    SalU256 am = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(a.mantissa)), (uint32_t)(ts - a.scale));
    SalU256 bm = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(b.mantissa)), (uint32_t)(ts - b.scale));
    bool an = a.mantissa < 0, bn = b.mantissa < 0;
    if (an == bn) return sal_dec_mk_wide(an, sal_u256_add(am, bm), (uint32_t)ts);
    int c = sal_u256_cmp(am, bm);
    if (c == 0) return (SalDecimal){ 0, 0 };
    return c > 0 ? sal_dec_mk_wide(an, sal_u256_sub(am, bm), (uint32_t)ts) : sal_dec_mk_wide(bn, sal_u256_sub(bm, am), (uint32_t)ts);
}
static inline SalDecimal sal_dec_sub(SalDecimal a, SalDecimal b) { return sal_dec_add(a, sal_dec_neg(b)); }
static inline SalDecimal sal_dec_mul(SalDecimal a, SalDecimal b) {
    SalU256 m = sal_u256_mul_u128(sal_dec_abs(a.mantissa), sal_dec_abs(b.mantissa));
    return sal_dec_mk_wide((a.mantissa < 0) != (b.mantissa < 0), m, (uint32_t)a.scale + (uint32_t)b.scale);
}
static inline int sal_dec_cmp(SalDecimal a, SalDecimal b) {
    if (a.mantissa == 0 && b.mantissa == 0) return 0;
    if (a.mantissa <= 0 && b.mantissa > 0) return -1;
    if (a.mantissa < 0 && b.mantissa == 0) return -1;
    if (a.mantissa >= 0 && b.mantissa < 0) return 1;
    if (a.mantissa > 0 && b.mantissa == 0) return 1;
    SalU256 am = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(a.mantissa)), (uint32_t)b.scale);
    SalU256 bm = sal_u256_mul_pow10(sal_u256_from_u128(sal_dec_abs(b.mantissa)), (uint32_t)a.scale);
    int c = sal_u256_cmp(am, bm);
    return a.mantissa > 0 ? c : -c;
}
static inline bool sal_dec_eq(SalDecimal a, SalDecimal b) { return sal_dec_cmp(a, b) == 0; }
static inline int64_t sal_dec_mantissa(SalDecimal d) {
    if (d.mantissa < (sal_i128)INT64_MIN || d.mantissa > (sal_i128)INT64_MAX) SAL_INT_TRAP(3);
    return (int64_t)d.mantissa;
}
static inline int64_t sal_dec_scale(SalDecimal d) { return (int64_t)d.scale; }
static inline sal_i128 sal_dec_trunc(SalDecimal d) {
    sal_i128 v = d.mantissa;
    for (uint8_t i = 0; i < d.scale; i++) v /= 10;
    return v;
}
static inline int64_t sal_dec_to_i64(SalDecimal d) {
    sal_i128 v = sal_dec_trunc(d);
    if (v < (sal_i128)INT64_MIN || v > (sal_i128)INT64_MAX) SAL_INT_TRAP(3);
    return (int64_t)v;
}
static inline uint64_t sal_dec_to_u64(SalDecimal d) {
    sal_i128 v = sal_dec_trunc(d);
    if (v < 0 || v > (sal_i128)UINT64_MAX) SAL_INT_TRAP(3);
    return (uint64_t)v;
}
/* Correctly rounded like the native runtime: `<mantissa>e-<scale>` parsed once by `strtod`
   (no decimal point, so the locale cannot interfere). */
static inline double sal_dec_to_f64(SalDecimal d) {
    char rev[40], buf[48];
    int k = 0, n = 0;
    sal_u128 m = sal_dec_abs(d.mantissa);
    do { rev[k++] = (char)('0' + (int)(m % 10U)); m /= 10U; } while (m != 0U && k < 39);
    if (d.mantissa < 0) buf[n++] = '-';
    while (k > 0) buf[n++] = rev[--k];
    buf[n++] = 'e'; buf[n++] = '-';
    buf[n++] = (char)('0' + d.scale / 10U); buf[n++] = (char)('0' + d.scale % 10U);
    buf[n] = '\0';
    return strtod(buf, NULL);
}
