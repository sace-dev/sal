fn sal_add_i32(a: i32, b: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    let ub: u32 = bitcast<u32>(b);
    let ur: u32 = ua + ub;
    if ((((ur ^ ua) & (ur ^ ub)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(ur);
}

fn sal_sub_i32(a: i32, b: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    let ub: u32 = bitcast<u32>(b);
    let ur: u32 = ua - ub;
    if ((((ua ^ ub) & (ua ^ ur)) & 0x80000000u) != 0u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(ur);
}

fn sal_mul_i32(a: i32, b: i32) -> i32 {
    if (a == 0i || b == 0i) { return 0i; }
    let neg: bool = (a < 0i) != (b < 0i);
    let ua: u32 = select(bitcast<u32>(a), 0u - bitcast<u32>(a), a < 0i);
    let ub: u32 = select(bitcast<u32>(b), 0u - bitcast<u32>(b), b < 0i);
    let a_hi: u32 = ua >> 16u;
    let a_lo: u32 = ua & 0xffffu;
    let b_hi: u32 = ub >> 16u;
    let b_lo: u32 = ub & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0i; }
    let mid: u32 = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0i; }
    let lo: u32 = a_lo * b_lo;
    let prod: u32 = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0i; }
    if (neg) {
        if (prod > 2147483648u) { sal_fault = 1u; return 0i; }
        return bitcast<i32>(0u - prod);
    }
    if (prod > 2147483647u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(prod);
}

fn sal_div_i32(a: i32, b: i32) -> i32 {
    if (b == 0i || (bitcast<u32>(a) == 0x80000000u && b == -1i)) { sal_fault = 1u; return 0i; }
    return a / b;
}

fn sal_rem_i32(a: i32, b: i32) -> i32 {
    if (b == 0i || (bitcast<u32>(a) == 0x80000000u && b == -1i)) { sal_fault = 1u; return 0i; }
    let q: i32 = a / b;
    return a - q * b;
}

fn sal_neg_i32(a: i32) -> i32 {
    let ua: u32 = bitcast<u32>(a);
    if (ua == 0x80000000u) { sal_fault = 1u; return 0i; }
    return bitcast<i32>(0u - ua);
}

fn sal_add_u32(a: u32, b: u32) -> u32 {
    if (a > 4294967295u - b) { sal_fault = 1u; return 0u; }
    return a + b;
}

fn sal_sub_u32(a: u32, b: u32) -> u32 {
    if (a < b) { sal_fault = 1u; return 0u; }
    return a - b;
}

fn sal_mul_u32(a: u32, b: u32) -> u32 {
    let a_hi: u32 = a >> 16u;
    let a_lo: u32 = a & 0xffffu;
    let b_hi: u32 = b >> 16u;
    let b_lo: u32 = b & 0xffffu;
    if (a_hi != 0u && b_hi != 0u) { sal_fault = 1u; return 0u; }
    let mid: u32 = a_hi * b_lo + a_lo * b_hi;
    if ((mid >> 16u) != 0u) { sal_fault = 1u; return 0u; }
    let lo: u32 = a_lo * b_lo;
    let prod: u32 = lo + (mid << 16u);
    if (prod < lo) { sal_fault = 1u; return 0u; }
    return prod;
}

fn sal_div_u32(a: u32, b: u32) -> u32 {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a / b;
}

fn sal_rem_u32(a: u32, b: u32) -> u32 {
    if (b == 0u) { sal_fault = 1u; return 0u; }
    return a % b;
}

fn sal_div_f32(a: f32, b: f32) -> f32 {
    if (b == 0.0) {
        let sign: u32 = (bitcast<u32>(a) ^ bitcast<u32>(b)) & 0x80000000u;
        if (a == 0.0 || (bitcast<u32>(a) & 0x7fffffffu) > 0x7f800000u) { return bitcast<f32>((sign & 0u) | 0x7fc00000u); }
        return bitcast<f32>(sign | 0x7f800000u);
    }
    return a / b;
}
