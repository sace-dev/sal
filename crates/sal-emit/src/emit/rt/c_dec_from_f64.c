#include <stdlib.h>
/* `Float64 as Decimal` exactly like the native runtime (Rust's shortest `Display` digits, then
   the `Decimal128` rules: scale <= 28, coefficient <= 10^34 - 1). From the exact expansion of
   `mag` (`%.770e`: every finite double has <= 767 significant digits), the first digit count
   whose truncation `d` or `d + 1` parses back to `mag` wins; if both do, the closer one, and on
   an exact tie the upper one (as Rust does). */
static inline bool sal_dec_f64_round_trips(double mag, uint64_t digits, int32_t e10) {
    char buf[48];
    int n = snprintf(buf, sizeof(buf), "%llue%d", (unsigned long long)digits, (int)e10);
    return n > 0 && n < (int)sizeof(buf) && strtod(buf, NULL) == mag;
}
static inline bool sal_dec_f64_shortest(double mag, uint64_t *digits, int32_t *e10) {
    char ex[800];
    int n = snprintf(ex, sizeof(ex), "%.770e", mag);
    if (n <= 0 || n >= (int)sizeof(ex) || ex[1] != '.') return false;
    int last = 2 + 770, exp_at = last;
    while (exp_at < n && ex[exp_at] != 'e') exp_at++;
    if (exp_at >= n) return false;
    int32_t top = (int32_t)strtol(ex + exp_at + 1, NULL, 10);
    uint64_t d = 0;
    for (int p = 1; p <= 17; p++) {
        d = d * 10U + (uint64_t)(ex[p == 1 ? 0 : p] - '0');
        int next = p + 1 < last ? ex[p + 1] : '0';
        int cmp = next > '5' ? 1 : next < '5' ? -1 : 0;
        for (int i = p + 2; cmp == 0 && i < last; i++) if (ex[i] != '0') cmp = 1;
        int32_t e = top - (p - 1);
        bool lo = d != 0U && sal_dec_f64_round_trips(mag, d, e), hi = sal_dec_f64_round_trips(mag, d + 1U, e);
        if (lo || hi) {
            *digits = (lo && (!hi || cmp < 0)) ? d : d + 1U;
            *e10 = e;
            return true;
        }
    }
    return false;
}
static inline SalDecimal sal_dec_from_f64(double v) {
    if (!(v == v) || !((v - v) == 0.0)) SAL_DEC_TRAP(3);
    if (v == 0.0) return (SalDecimal){ 0, 0 };
    uint64_t digits = 0;
    int32_t e10 = 0;
    if (!sal_dec_f64_shortest(v < 0.0 ? -v : v, &digits, &e10)) SAL_DEC_TRAP(3);
    while (digits % 10U == 0U) { digits /= 10U; e10++; }
    SalU256 m = sal_u256_from_u128((sal_u128)digits);
    if (e10 >= 0) {
        if (e10 > 34) SAL_DEC_TRAP(1);
        return sal_dec_mk_wide(v < 0.0, sal_u256_mul_pow10(m, (uint32_t)e10), 0U);
    }
    if (-e10 > 28) SAL_DEC_TRAP(1);
    return sal_dec_mk_wide(v < 0.0, m, (uint32_t)(-e10));
}
