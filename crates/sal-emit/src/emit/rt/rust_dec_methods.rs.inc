impl SalDecimal {
    pub fn from_int(v: i64) -> Self { Self { mantissa: i128::from(v), scale: 0 } }
    pub fn from_u64(v: u64) -> Self { Self { mantissa: i128::from(v), scale: 0 } }
    pub fn from_scaled(m: i64, s: i64) -> Self {
        if !(0..=28).contains(&s) { sal_trap("sal: decimal scale overflow"); }
        Self { mantissa: i128::from(m), scale: s as u8 }
    }
    pub fn parse(s: &str) -> Self {
        let t = s.trim();
        if t.is_empty() { sal_trap("sal: invalid decimal"); }
        let (neg, rest) = if let Some(r) = t.strip_prefix('-') { (true, r) }
            else if let Some(r) = t.strip_prefix('+') { (false, r) } else { (false, t) };
        let (int_p, frac_p) = match rest.split_once('.') { Some((a, b)) => (a, b), None => (rest, "") };
        if int_p.is_empty() && frac_p.is_empty() { sal_trap("sal: invalid decimal"); }
        let mut mag: u128 = 0;
        let mut digits = 0u32;
        for b in int_p.bytes().chain(frac_p.bytes()) {
            if !b.is_ascii_digit() { sal_trap("sal: invalid decimal"); }
            let d = u128::from(b - b'0');
            if mag != 0 || d != 0 { digits += 1; }
            if digits > 34 { sal_trap("sal: decimal overflow"); }
            mag = mag * 10 + d;
            if mag > SAL_DEC_MAX_COEFF { sal_trap("sal: decimal overflow"); }
        }
        let sc = match <u8 as std::convert::TryFrom<usize>>::try_from(frac_p.len()) { Ok(v) if v <= 28 => v, _ => sal_trap("sal: decimal scale overflow") };
        Self { mantissa: if neg { -(mag as i128) } else { mag as i128 }, scale: sc }
    }
    pub fn from_f64(v: f64) -> Self {
        if !v.is_finite() { sal_trap("sal: non-finite float to decimal"); }
        let d = Self::parse(&v.to_string());
        sal_dec_mk_wide(d.mantissa < 0, sal_u256_from(d.mantissa.unsigned_abs()), u32::from(d.scale))
    }
    pub fn neg(self) -> Self { Self { mantissa: -self.mantissa, scale: self.scale } }
    pub fn add(self, rhs: Self) -> Self {
        let ts = self.scale.max(rhs.scale);
        let am = sal_u256_mul_pow10(sal_u256_from(self.mantissa.unsigned_abs()), u32::from(ts - self.scale));
        let bm = sal_u256_mul_pow10(sal_u256_from(rhs.mantissa.unsigned_abs()), u32::from(ts - rhs.scale));
        let (an, bn) = (self.mantissa < 0, rhs.mantissa < 0);
        if an == bn { return sal_dec_mk_wide(an, sal_u256_add(am, bm), u32::from(ts)); }
        match sal_u256_cmp(am, bm) {
            std::cmp::Ordering::Equal => Self { mantissa: 0, scale: 0 },
            std::cmp::Ordering::Greater => sal_dec_mk_wide(an, sal_u256_sub(am, bm), u32::from(ts)),
            std::cmp::Ordering::Less => sal_dec_mk_wide(bn, sal_u256_sub(bm, am), u32::from(ts)),
        }
    }
    pub fn sub(self, rhs: Self) -> Self { self.add(rhs.neg()) }
    pub fn mul(self, rhs: Self) -> Self {
        let m = sal_u256_mul_u128(self.mantissa.unsigned_abs(), rhs.mantissa.unsigned_abs());
        sal_dec_mk_wide((self.mantissa < 0) != (rhs.mantissa < 0), m, u32::from(self.scale) + u32::from(rhs.scale))
    }
    pub fn cmp_val(self, other: Self) -> std::cmp::Ordering {
        match (self.mantissa.cmp(&0), other.mantissa.cmp(&0)) {
            (std::cmp::Ordering::Equal, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Equal,
            (std::cmp::Ordering::Less | std::cmp::Ordering::Equal, std::cmp::Ordering::Greater)
            | (std::cmp::Ordering::Less, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Less,
            (std::cmp::Ordering::Greater | std::cmp::Ordering::Equal, std::cmp::Ordering::Less)
            | (std::cmp::Ordering::Greater, std::cmp::Ordering::Equal) => return std::cmp::Ordering::Greater,
            _ => {}
        }
        let lhs = sal_u256_mul_pow10(sal_u256_from(self.mantissa.unsigned_abs()), u32::from(other.scale));
        let rhs = sal_u256_mul_pow10(sal_u256_from(other.mantissa.unsigned_abs()), u32::from(self.scale));
        if self.mantissa > 0 { sal_u256_cmp(lhs, rhs) } else { sal_u256_cmp(rhs, lhs) }
    }
    pub fn mantissa_i64(self) -> i64 {
        match <i64 as std::convert::TryFrom<i128>>::try_from(self.mantissa) { Ok(v) => v, Err(_) => sal_trap("sal: decimal mantissa overflow") }
    }
    pub fn scale_i64(self) -> i64 { i64::from(self.scale) }
    fn trunc_i128(self) -> i128 {
        let mut v = self.mantissa;
        for _ in 0..self.scale { v /= 10; }
        v
    }
    pub fn to_i64(self) -> i64 {
        match <i64 as std::convert::TryFrom<i128>>::try_from(self.trunc_i128()) { Ok(v) => v, Err(_) => sal_trap("sal: decimal out of i64 range") }
    }
    pub fn to_u64(self) -> u64 {
        match <u64 as std::convert::TryFrom<i128>>::try_from(self.trunc_i128()) { Ok(v) => v, Err(_) => sal_trap("sal: decimal out of u64 range") }
    }
    /// Correctly rounded (`mantissa e-scale` parsed once), like the native runtime.
    pub fn to_f64(self) -> f64 {
        format!("{}e-{}", self.mantissa, self.scale).parse::<f64>().unwrap_or(0.0)
    }
}
impl PartialEq for SalDecimal { fn eq(&self, other: &Self) -> bool { self.cmp_val(*other) == std::cmp::Ordering::Equal } }
impl Eq for SalDecimal {}
impl PartialOrd for SalDecimal { fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) } }
impl Ord for SalDecimal { fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.cmp_val(*other) } }
