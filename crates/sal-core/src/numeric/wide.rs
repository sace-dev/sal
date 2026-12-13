//! Exact signed analysis domain for all SAL integers. Products of two full
//! unsigned 128-bit values may still exceed this domain; a failed checked
//! operation means unknown, never a wrapped interval endpoint.

pub use ethnum::I256 as WideInt;

impl super::IntWidth {
    /// Mathematical maximum, including the upper half of `UInt128`.
    #[must_use]
    pub fn wide_max(self) -> WideInt {
        if self == Self::UInt128 { WideInt::from(u128::MAX) } else { WideInt::from(self.max_val()) }
    }
}

#[cfg(test)]
mod tests {
    use super::WideInt;

    #[test]
    fn unsigned_extrema() {
        let top = WideInt::from(u128::MAX);
        let signed = WideInt::from(i128::MAX);
        assert_eq!(top.to_string(), "340282366920938463463374607431768211455");
        assert_eq!(top.min(signed), signed);
        assert_eq!(top.max(signed), top);
        assert_eq!(signed.checked_add(signed), top.checked_sub(WideInt::ONE));
        assert_eq!(top.checked_mul(top), None);
        let product = top.checked_mul(signed);
        assert_eq!(product.and_then(|n| n.checked_div(top)), Some(signed));
        assert_eq!(product.and_then(|n| n.checked_rem(top)), Some(WideInt::ZERO));
    }

    #[test]
    fn signed_limits() {
        let low = WideInt::from(i128::MIN);
        assert_eq!(low.checked_mul(WideInt::from(u128::MAX)).and_then(|n| n.checked_add(low)), Some(WideInt::MIN));
        assert_eq!(WideInt::MIN.checked_sub(WideInt::ONE), None);
        assert_eq!(WideInt::MAX.checked_add(WideInt::ONE), None);
        assert_eq!(WideInt::MIN.checked_div(-WideInt::ONE), None);
        assert_eq!(WideInt::MIN.checked_rem(-WideInt::ONE), None);
        assert_eq!(low.checked_div(WideInt::ZERO), None);
        assert_eq!(low.checked_rem(WideInt::ZERO), None);
    }
}
