//! Deterministic, zero-GC `Decimal128` handles and raw `Bytes` handle tables.
//!
//! A `Decimal128` handle is one `i64` word. A value whose mantissa fits 58 signed bits
//! (every amount up to about +/-1.4e17 units of its scale) is packed *into* a negative word:
//! bit 63 set, the scale (`0..=28`) in bits 58..=62 and the two's-complement mantissa in bits
//! 0..=57. It owns no runtime memory, so a 10M-iteration `Decimal` accumulation loop runs in
//! O(1) memory with no release at all. Wider values live in the positive-handle table, freed
//! by `sal_rt_dec_drop` or the frame release (`sal_rt_dec_mark` / `sal_rt_dec_release_from`).
//! `0` stays the invalid handle and every `sal_rt_dec_*` C signature is unchanged.

use super::{RuntimeState, alloc_handle, with_state};
use sal_core::numeric::Decimal128;
use sal_mir::trap::TrapCode;
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeSet;

thread_local! {
    /// [`TrapCode`] of the first runtime error since the last take (`0`: none).
    static LAST_ARITH_ERROR: Cell<u8> = const { Cell::new(0) };
    static THREAD_DEC_HANDLES: RefCell<Vec<i64>> = const { RefCell::new(Vec::new()) };
    static THREAD_DEC_KEEP: RefCell<BTreeSet<i64>> = const { RefCell::new(BTreeSet::new()) };
}

/// Mantissa bits of a packed (negative) `Decimal128` word.
const PACKED_MANTISSA_BITS: u32 = 58;

/// Record runtime error `code` in this thread's sticky error flag, unless one is already pending
/// (a no-op after thread-local teardown, when reads report [`TrapCode::Overflow`]).
pub(crate) fn set_rt_error(code: TrapCode) {
    let _ = LAST_ARITH_ERROR.try_with(|flag| if flag.get() == 0 { flag.set(code.code()) });
}

// @sace-calls set_rt_error
/// Set this thread's sticky error flag with [`TrapCode::Overflow`].
pub(crate) fn set_arith_error_flag() {
    set_rt_error(TrapCode::Overflow);
}

// @sace-calls set_rt_error
/// Record runtime error `code` and return the `0` trap sentinel.
pub(crate) fn trap_with(code: TrapCode) -> i64 {
    set_rt_error(code);
    0
}

/// The packed word of `value`, if its mantissa fits [`PACKED_MANTISSA_BITS`] signed bits.
fn dec_pack(value: Decimal128) -> Option<i64> {
    let mantissa = i64::try_from(value.mantissa()).ok()?;
    let limit = 1_i64 << (PACKED_MANTISSA_BITS - 1);
    if !(-limit..limit).contains(&mantissa) {
        return None;
    }
    let low = mantissa.cast_unsigned() & ((1_u64 << PACKED_MANTISSA_BITS) - 1);
    Some(((1_u64 << 63) | (u64::from(value.scale()) << PACKED_MANTISSA_BITS) | low).cast_signed())
}

/// The value of a packed word (`None` for a table handle or a scale above 28).
fn dec_unpack(word: i64) -> Option<Decimal128> {
    if word >= 0 {
        return None;
    }
    let bits = word.cast_unsigned();
    let scale = u8::try_from((bits >> PACKED_MANTISSA_BITS) & 0x1F).ok()?;
    let shift = 64 - PACKED_MANTISSA_BITS;
    let mantissa = (bits << shift).cast_signed() >> shift;
    Decimal128::from_scaled(i128::from(mantissa), scale).ok()
}

// @sace-calls dec_unpack
/// The value of handle `h` (packed word or live table entry).
fn dec_value(st: &RuntimeState, h: i64) -> Option<Decimal128> {
    if h < 0 { dec_unpack(h) } else { st.decimals.get(&h).copied() }
}

// @sace-calls dec_pack
/// A handle for `value`: packed when it fits, else a new table entry owned by this thread's frame.
fn insert_decimal(st: &mut RuntimeState, value: Decimal128) -> i64 {
    if let Some(word) = dec_pack(value) {
        return word;
    }
    let Some(id) = alloc_handle(st) else {
        set_arith_error_flag();
        return 0;
    };
    st.decimals.insert(id, value);
    let _ = THREAD_DEC_HANDLES.try_with(|handles| handles.try_borrow_mut().map(|mut handles| handles.push(id)));
    id
}

// @sace-calls insert_decimal
/// A handle for `parsed`, or `0` and sticky error `code` when it is `None`.
fn dec_handle_or_error(parsed: Option<Decimal128>, code: TrapCode) -> i64 {
    with_state(|st| match parsed {
        Some(dec) => insert_decimal(st, dec),
        None => trap_with(code),
    })
}

// @sace-calls dec_value
// @sace-calls insert_decimal
/// `op` on the values of `a` and `b` as a new handle (`0` + sticky error if invalid or `op` fails).
fn dec_rt_binary(a: i64, b: i64, op: impl FnOnce(Decimal128, Decimal128) -> Option<Decimal128>) -> i64 {
    with_state(|st| match dec_value(st, a).zip(dec_value(st, b)).and_then(|(x, y)| op(x, y)) {
        Some(v) => insert_decimal(st, v),
        None => {
            set_arith_error_flag();
            0
        }
    })
}

// @sace-calls dec_value
/// `f` of the value of `h`, or `invalid` (and sticky error `code`) if `h` is invalid or `f` fails.
fn dec_query<T>(h: i64, invalid: T, code: TrapCode, f: impl FnOnce(Decimal128) -> Option<T>) -> T {
    with_state(|st| dec_value(st, h).and_then(f)).unwrap_or_else(|| {
        set_rt_error(code);
        invalid
    })
}

/// Return the number of currently live `Decimal128` table entries and `Bytes` handles
/// (packed `Decimal128` words own no memory and are not counted).
#[must_use]
pub fn live_decimal_bytes_allocations() -> usize {
    with_state(|st| st.decimals.len().saturating_add(st.bytes.len()))
}

/// Return the [`TrapCode`] (`1..=6`) of the pending sticky runtime error, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_has_arith_error() -> i64 {
    i64::from(LAST_ARITH_ERROR.try_with(Cell::get).unwrap_or(TrapCode::Overflow.code()))
}

/// Set the sticky runtime arithmetic/trap error flag for the current thread (returns `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_arith_error() -> i64 {
    set_arith_error_flag();
    0
}

/// Return the [`TrapCode`] (`1..=6`) of the pending sticky runtime error and clear it, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_take_arith_error() -> i64 {
    i64::from(LAST_ARITH_ERROR.try_with(|flag| flag.replace(0)).unwrap_or(TrapCode::Overflow.code()))
}

/// Make a `Decimal128` handle from a signed 64-bit integer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_int(val: i64) -> i64 {
    with_state(|st| insert_decimal(st, Decimal128::from_int(val)))
}

/// Make a `Decimal128` handle from an unsigned 64-bit integer passed in an `i64` register.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_u64(val: i64) -> i64 {
    with_state(|st| insert_decimal(st, Decimal128::from_u64(val.cast_unsigned())))
}

// @sace-calls dec_handle_or_error
/// Make a `Decimal128` handle from `(mantissa, scale)` (`0` + sticky error on invalid/overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_scaled(mantissa: i64, scale: i64) -> i64 {
    let parsed = u8::try_from(scale).ok().and_then(|s| Decimal128::from_scaled(i128::from(mantissa), s).ok());
    dec_handle_or_error(parsed, TrapCode::Cast)
}

// @sace-calls ffi_byte_slice
// @sace-calls dec_handle_or_error
/// Make an exact base-10 `Decimal128` handle by parsing a UTF-8 decimal string.
///
/// Returns `0` (and sets sticky arithmetic error) on invalid length, null pointer,
/// non-UTF-8 input, or decimal overflow.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_dec_from_str(ptr: *const u8, len: i64) -> i64 {
    // SAFETY: Caller's contract matches `bytes::ffi_byte_slice`.
    let parsed = unsafe { super::bytes::ffi_byte_slice(ptr, len) }
        .filter(|bytes| !bytes.is_empty())
        .and_then(|bytes| std::str::from_utf8(bytes).ok())
        .and_then(|text| Decimal128::parse_str(text).ok());
    dec_handle_or_error(parsed, TrapCode::Overflow)
}

// @sace-calls dec_handle_or_error
/// Make a `Decimal128` handle converted from an `f64` (`0` + sticky error on NaN/Inf/overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_from_f64(val: f64) -> i64 {
    let parsed = Decimal128::from_f64(val).ok();
    dec_handle_or_error(parsed, TrapCode::Cast)
}

// @sace-calls dec_rt_binary
/// Add two `Decimal128` handles (`0` + sticky error on invalid handle or overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_add(a: i64, b: i64) -> i64 {
    dec_rt_binary(a, b, |x, y| x.checked_add(y).ok())
}

// @sace-calls dec_rt_binary
/// Subtract two `Decimal128` handles (`0` + sticky error on invalid handle or overflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_sub(a: i64, b: i64) -> i64 {
    dec_rt_binary(a, b, |x, y| x.checked_sub(y).ok())
}

// @sace-calls dec_rt_binary
/// Multiply two `Decimal128` handles (`0` + sticky error on invalid handle or overflow/scaleOverflow).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mul(a: i64, b: i64) -> i64 {
    dec_rt_binary(a, b, |x, y| x.checked_mul(y).ok())
}

// @sace-calls dec_rt_binary
/// Negate a `Decimal128` handle (`0` + sticky error on invalid handle).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_neg(a: i64) -> i64 {
    dec_rt_binary(a, a, |x, _| Some(x.neg()))
}

// @sace-calls dec_value
/// Return `1` if two `Decimal128` handles represent equal rational values (`1.0 == 1.00`), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_eq(a: i64, b: i64) -> i64 {
    with_state(|st| dec_value(st, a).zip(dec_value(st, b)).map_or(0, |(x, y)| i64::from(x.eq_val(y))))
}

// @sace-calls dec_value
/// Return `1` if `a < b` as exact decimals, else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_lt(a: i64, b: i64) -> i64 {
    with_state(|st| dec_value(st, a).zip(dec_value(st, b)).map_or(0, |(x, y)| i64::from(x.cmp_val(y) == Ordering::Less)))
}

// @sace-calls dec_value
/// Compare two `Decimal128` handles: `-1` (Less), `0` (Equal), `1` (Greater), `-2` (invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_cmp(a: i64, b: i64) -> i64 {
    with_state(|st| match dec_value(st, a).zip(dec_value(st, b)).map(|(x, y)| x.cmp_val(y)) {
        Some(Ordering::Less) => -1,
        Some(Ordering::Equal) => 0,
        Some(Ordering::Greater) => 1,
        None => -2,
    })
}

// @sace-calls dec_query
/// Return the signed 64-bit mantissa of a `Decimal128` handle (`0` + sticky error if invalid or exceeds `i64`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mantissa(handle: i64) -> i64 {
    dec_query(handle, 0, TrapCode::Overflow, |d| i64::try_from(d.mantissa()).ok())
}

// @sace-calls dec_value
/// Return the base-10 scale (`0..=28`) of a `Decimal128` handle (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_scale(handle: i64) -> i64 {
    with_state(|st| dec_value(st, handle).map_or(0, |d| i64::from(d.scale())))
}

// @sace-calls dec_query
/// Truncate a `Decimal128` handle toward zero into `i64` (`0` + sticky error if invalid or out of range).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_int(handle: i64) -> i64 {
    dec_query(handle, 0, TrapCode::Cast, |d| d.to_i64_checked().ok())
}

// @sace-calls dec_value
/// Fold a `Decimal128` handle into structural hash accumulator `acc`, matching the reference
/// interpreter word for word: trailing decimal zeros are stripped from the full `i128`
/// mantissa (so `1.0`, `1.00` and `1` agree, zero hashes as `(0, 0)` and no mantissa ever
/// overflows), then `[mantissa_lo, mantissa_hi, scale]` are mixed with `sal_rt_hash_mix`.
/// An invalid handle hashes like zero and sets the sticky arithmetic error flag.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_hash(acc: i64, handle: i64) -> i64 {
    let parts = with_state(|st| dec_value(st, handle).map(|d| (d.mantissa(), d.scale())));
    let (mut mantissa, mut scale) = parts.unwrap_or_else(|| {
        set_arith_error_flag();
        (0, 0)
    });
    while scale > 0 && mantissa % 10 == 0 {
        mantissa /= 10;
        scale -= 1;
    }
    let bits = mantissa.cast_unsigned();
    let low = u64::try_from(bits & u128::from(u64::MAX)).unwrap_or(0).cast_signed();
    let high = u64::try_from(bits >> 64).unwrap_or(0).cast_signed();
    [low, high, i64::from(scale)].into_iter().fold(acc, |h, word| super::sal_rt_hash_mix(h, word))
}

// @sace-calls dec_query
/// Truncate a `Decimal128` handle toward zero into `u64` (returned as bit-identical `i64`;
/// sets sticky arithmetic error and returns `0` if invalid or outside `[0, u64::MAX]`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_u64(handle: i64) -> i64 {
    dec_query(handle, 0, TrapCode::Cast, |d| d.to_u64_checked().ok().map(u64::cast_signed))
}

// @sace-calls dec_value
/// Convert a `Decimal128` handle into `f64` (`0.0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_to_f64(handle: i64) -> f64 {
    with_state(|st| dec_value(st, handle).map_or(0.0, Decimal128::to_f64))
}

/// Free a `Decimal128` table handle (`1` if removed; `0` if invalid, already dropped, or a
/// packed word, which owns nothing).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(st.decimals.remove(&handle).is_some()))
}

/// Return the current thread-local frame watermark for `Decimal128` cleanup.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_mark() -> i64 {
    let len = THREAD_DEC_HANDLES.try_with(|handles| handles.try_borrow().map_or(usize::MAX, |handles| handles.len()));
    len.map_or(i64::MAX, |len| i64::try_from(len).unwrap_or(i64::MAX))
}

/// Mark a `Decimal128` table handle to survive the immediately following
/// `sal_rt_dec_release_from` on this thread (packed words need no keeping).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_keep(handle: i64) -> i64 {
    if handle > 0 {
        let _ = THREAD_DEC_KEEP.try_with(|keep| keep.try_borrow_mut().map(|mut keep| keep.insert(handle)));
    }
    0
}

/// Free every `Decimal128` table handle allocated on the current thread since `mark`, except
/// `keep` (`-1` for none) and any handles marked via `sal_rt_dec_keep`; returns count freed.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_dec_release_from(mark: i64, keep: i64) -> i64 {
    let taken = THREAD_DEC_KEEP.try_with(|k| k.try_borrow_mut().map(|mut k| std::mem::take(&mut *k)).unwrap_or_default());
    let mut keep_set = taken.unwrap_or_default();
    if keep > 0 {
        keep_set.insert(keep);
    }
    let Ok(start) = usize::try_from(mark) else {
        return 0;
    };
    let drained: Vec<i64> = THREAD_DEC_HANDLES
        .try_with(|handles| {
            let Ok(mut vec) = handles.try_borrow_mut() else { return Vec::new() };
            if start >= vec.len() {
                return Vec::new();
            }
            vec.drain(start..).collect()
        })
        .unwrap_or_default();
    let mut survived = Vec::new();
    let mut freed = 0_i64;
    with_state(|st| {
        for id in drained {
            if keep_set.remove(&id) {
                survived.push(id);
            } else if st.decimals.remove(&id).is_some() {
                freed = freed.saturating_add(1);
            }
        }
    });
    if !survived.is_empty() {
        let _ = THREAD_DEC_HANDLES.try_with(|handles| handles.try_borrow_mut().map(|mut handles| handles.extend(survived)));
    }
    freed
}
