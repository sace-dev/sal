int sal_add_i32(int a, int b) {
    uint ua = uint(a);
    uint ub = uint(b);
    uint ur = ua + ub;
    if ((((ur ^ ua) & (ur ^ ub)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0; }
    return int(ur);
}

int sal_sub_i32(int a, int b) {
    uint ua = uint(a);
    uint ub = uint(b);
    uint ur = ua - ub;
    if ((((ua ^ ub) & (ua ^ ur)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0; }
    return int(ur);
}

int sal_mul_i32(int a, int b) {
    if (a == 0 || b == 0) { return 0; }
    bool neg = (a < 0) != (b < 0);
    uint ua = a < 0 ? 0u - uint(a) : uint(a);
    uint ub = b < 0 ? 0u - uint(b) : uint(b);
    uint a_hi = ua >> 16u;
    uint a_lo = ua & 0xffffu;
    uint b_hi = ub >> 16u;
    uint b_lo = ub & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0; }
    uint mid = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0; }
    uint lo = a_lo * b_lo;
    uint prod = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0; }
    if (neg) {
        if (prod > 2147483648u) { sal_fault = 1u; return 0; }
        return int(0u - prod);
    }
    if (prod > 2147483647u) { sal_fault = 1u; return 0; }
    return int(prod);
}

int sal_div_i32(int a, int b) {
    if (b == 0 || (uint(a) == 0x80000000u && b == -1)) { sal_fault = 1u; return 0; }
    return a / b;
}

int sal_rem_i32(int a, int b) {
    if (b == 0 || (uint(a) == 0x80000000u && b == -1)) { sal_fault = 1u; return 0; }
    int q = a / b;
    return a - q * b;
}

int sal_neg_i32(int a) {
    uint ua = uint(a);
    if (ua == 0x80000000u) { sal_fault = 1u; return 0; }
    return int(0u - ua);
}

uint sal_add_u32(uint a, uint b) {
    if (a > 4294967295u - b) { sal_fault = 1u; return 0u; }
    return a + b;
}

uint sal_sub_u32(uint a, uint b) {
    if (a < b) { sal_fault = 1u; return 0u; }
    return a - b;
}

uint sal_mul_u32(uint a, uint b) {
    uint a_hi = a >> 16u;
    uint a_lo = a & 0xffffu;
    uint b_hi = b >> 16u;
    uint b_lo = b & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0u; }
    uint mid = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0u; }
    uint lo = a_lo * b_lo;
    uint prod = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0u; }
    return prod;
}

uint sal_div_u32(uint a, uint b) {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a / b;
}

uint sal_rem_u32(uint a, uint b) {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a % b;
}

float sal_div_f32(float a, float b) {
    if (b == 0.0) {
        if (a == 0.0 || (floatBitsToUint(a) & 0x7fffffffu) > 0x7f800000u) { return uintBitsToFloat(0x7fc00000u); }
        return ((floatBitsToUint(a) ^ floatBitsToUint(b)) & 0x80000000u) != 0u ? uintBitsToFloat(0xff800000u) : uintBitsToFloat(0x7f800000u);
    }
    return a / b;
}
