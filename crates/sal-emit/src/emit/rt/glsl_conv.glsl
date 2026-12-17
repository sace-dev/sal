uint sal_i32_to_u32(int a) {
    if (a < 0) { sal_fault = 1u; return 0u; }
    return uint(a);
}

int sal_u32_to_i32(uint a) {
    if (a > 2147483647u) { sal_fault = 1u; return 0; }
    return int(a);
}

int sal_f32_to_i32(float x) {
    uint bits = floatBitsToUint(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x < -2147483648.0 || x >= 2147483648.0) { sal_fault = 1u; return 0; }
    return int(x);
}

uint sal_f32_to_u32(float x) {
    uint bits = floatBitsToUint(x);
    if ((bits & 0x7f800000u) == 0x7f800000u || x <= -1.0 || x >= 4294967296.0) { sal_fault = 1u; return 0u; }
    return uint(trunc(x));
}

uint sal_count_i32(int n) {
    if (n < 0 || n >= 32) { sal_fault = 1u; return 0u; }
    return uint(n);
}

uint sal_count_u32(uint n) {
    if (n >= 32u) { sal_fault = 1u; return 0u; }
    return n;
}

uint sal_index_i32(int i, uint n) {
    if (i < 0 || uint(i) >= n) { sal_fault = 1u; return 0u; }
    return uint(i);
}

uint sal_index_u32(uint i, uint n) {
    if (i >= n) { sal_fault = 1u; return 0u; }
    return i;
}

int sal_rotl_i32(int a, uint n) {
    uint u = uint(a);
    return int((u << n) | (u >> ((32u - n) % 32u)));
}

int sal_rotr_i32(int a, uint n) {
    uint u = uint(a);
    return int((u >> n) | (u << ((32u - n) % 32u)));
}

uint sal_rotl_u32(uint a, uint n) {
    return (a << n) | (a >> ((32u - n) % 32u));
}

uint sal_rotr_u32(uint a, uint n) {
    return (a >> n) | (a << ((32u - n) % 32u));
}
