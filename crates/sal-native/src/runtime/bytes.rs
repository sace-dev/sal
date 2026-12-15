//! `Bytes` handle table, `Bytes` <-> `String` builtins (`bytesFromString`, `bytesToString`,
//! `bytesSlice`, `bytesAppend`), and C-ABI raw byte-slice helpers (`ffi_byte_slice`,
//! `buf_data_addr`, `sal_rt_bytes_data`, `sal_rt_bytes_from_slice`, `sal_rt_str_from_utf8_owned`).
//!
//! Every handle minted here is fresh and dynamic: the compiler's scope-exit release frees it like
//! any other buffer (unlike `sal_rt_str_from_utf8`, which interns a literal for the lifetime of
//! the thread). A `String` handle is only ever minted from valid UTF-8, so neither SAL code nor a
//! stdlib extern can forge invalid text: invalid bytes trap [`TrapCode::Cast`] and return `0`.

use super::decimal::{set_arith_error_flag, trap_with};
use super::ordered::count_i64;
use super::{RuntimeState, alloc_handle, insert_string, with_state};
use sal_mir::trap::TrapCode;

/// Store `data` under a fresh `Bytes` handle (`0` once the thread's handle space is exhausted).
fn mint_bytes(st: &mut RuntimeState, data: Vec<u8>) -> i64 {
    let Some(id) = alloc_handle(st) else {
        return 0;
    };
    st.bytes.insert(id, data);
    id
}

/// Non-dangling address of `buf` for C FFI (`static EMPTY` for empty buffers so C callers never
/// observe the dangling sentinel of an empty `Vec`).
pub(crate) fn buf_data_addr(buf: &[u8]) -> i64 {
    static EMPTY: [u8; 1] = [0];
    let data = if buf.is_empty() { EMPTY.as_ptr() } else { buf.as_ptr() };
    i64::try_from(data.addr()).unwrap_or(0)
}

/// Borrow `ptr[0..len]` after validating length, nullness, and `isize::MAX`: empty slice for
/// `len == 0` (any `ptr`, null included); `None` for negative length or null / oversized non-empty.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for lifetime `'a`.
pub(crate) unsafe fn ffi_byte_slice<'a>(ptr: *const u8, len: i64) -> Option<&'a [u8]> {
    let n = usize::try_from(len).ok()?;
    if n == 0 {
        return Some(&[]);
    }
    if ptr.is_null() || n > isize::MAX as usize {
        return None;
    }
    // SAFETY: Caller guarantees `ptr` is valid for `n` readable bytes; non-null and <= isize::MAX checked.
    Some(unsafe { std::slice::from_raw_parts(ptr, n) })
}

// @sace-calls mint_bytes
/// Allocate a new empty `Bytes` buffer handle (distinct from UTF-8 `String` handles).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_new() -> i64 {
    with_state(|st| mint_bytes(st, Vec::new()))
}

// @sace-calls release_bytes
/// Free a `Bytes` handle (`1` if removed, `0` if invalid or already dropped); a buffer marked by
/// `sal_rt_secret_scrub_bytes` is zeroed first.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_drop(handle: i64) -> i64 {
    with_state(|st| i64::from(super::secret::release_bytes(&mut st.bytes, &mut st.secret, handle).is_some()))
}

/// Return the byte length of a `Bytes` handle (`0` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_len(handle: i64) -> i64 {
    with_state(|st| st.bytes.get(&handle).map_or(0, |buf| count_i64(buf.len())))
}

/// Append a byte (`0..=255`) to a `Bytes` handle and return the new length (`-1` if invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_push(handle: i64, byte: i64) -> i64 {
    let Ok(b) = u8::try_from(byte) else {
        return -1;
    };
    with_state(|st| {
        let Some(buf) = st.bytes.get_mut(&handle) else {
            return -1;
        };
        buf.push(b);
        count_i64(buf.len())
    })
}

/// Return the byte (`0..=255`) at `idx` in a `Bytes` handle, trapping (sticky error + `-1`) if
/// `idx` is out of bounds ([`TrapCode::Bounds`]) or `handle` is invalid ([`TrapCode::Overflow`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_get(handle: i64, idx: i64) -> i64 {
    with_state(|st| {
        let Some(buf) = st.bytes.get(&handle) else {
            set_arith_error_flag();
            return -1;
        };
        let byte = usize::try_from(idx).ok().and_then(|i| buf.get(i));
        byte.map_or_else(|| trap_with(TrapCode::Bounds) - 1, |&b| i64::from(b))
    })
}

/// Overwrite byte at `idx` in a `Bytes` handle (`1` on success, `0` if invalid/out of bounds).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_set(handle: i64, idx: i64, byte: i64) -> i64 {
    let (Ok(i), Ok(b)) = (usize::try_from(idx), u8::try_from(byte)) else {
        return 0;
    };
    with_state(|st| {
        let Some(slot) = st.bytes.get_mut(&handle).and_then(|buf| buf.get_mut(i)) else {
            return 0;
        };
        *slot = b;
        1
    })
}

// @sace-calls mint_bytes
/// `bytesFromString`: a fresh `Bytes` copy of the UTF-8 bytes of string `text` (`0` if `text`
/// is not a live string handle).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_from_str(text: i64) -> i64 {
    with_state(|st| {
        let Some(data) = st.strings.get(&text).cloned() else {
            return 0;
        };
        mint_bytes(st, data)
    })
}

// @sace-calls insert_string
// @sace-calls trap_with
/// `bytesToString`: a fresh, non-interned `String` holding the bytes of `data`. Traps
/// ([`TrapCode::Cast`], sticky error + `0`) when they are not valid UTF-8 or `data` is not a live
/// `Bytes` handle, so a `String` handle never holds invalid text.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_to_str(data: i64) -> i64 {
    with_state(|st| {
        let text = st.bytes.get(&data).filter(|buf| std::str::from_utf8(buf).is_ok()).cloned();
        text.map_or_else(|| trap_with(TrapCode::Cast), |text| insert_string(st, text))
    })
}

// @sace-calls mint_bytes
// @sace-calls trap_with
/// `bytesSlice`: a fresh `Bytes` copy of `data[start..end]`. Traps ([`TrapCode::Bounds`],
/// sticky error + `0`) when `start < 0`, `end < start`, `end > len` or `data` is not a live
/// `Bytes` handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_slice(data: i64, start: i64, end: i64) -> i64 {
    with_state(|st| {
        let range = usize::try_from(start).ok().zip(usize::try_from(end).ok()).filter(|&(s, e)| s <= e);
        let part = st.bytes.get(&data).zip(range).and_then(|(buf, (s, e))| buf.get(s..e)).map(<[u8]>::to_vec);
        part.map_or_else(|| trap_with(TrapCode::Bounds), |part| mint_bytes(st, part))
    })
}

/// `bytesAppend`: append every byte of `src` to `dst` in place and return the new length of
/// `dst` (`-1`, nothing changed, if either is not a live `Bytes` handle). `dst == src` doubles
/// the buffer: the appended bytes are the ones `src` held before the call.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_append(dst: i64, src: i64) -> i64 {
    with_state(|st| {
        if dst == src {
            let Some(buf) = st.bytes.get_mut(&dst) else {
                return -1;
            };
            buf.extend_from_within(..);
            return count_i64(buf.len());
        }
        let Some(mut buf) = st.bytes.remove(&dst) else {
            return -1;
        };
        let appended = st.bytes.get(&src).map(|tail| buf.extend_from_slice(tail)).is_some();
        let len = count_i64(buf.len());
        st.bytes.insert(dst, buf);
        if appended { len } else { -1 }
    })
}

// @sace-calls buf_data_addr
/// Address of the first byte of a `Bytes` handle (`0` if `handle` is invalid or dropped), so a
/// trusted `sal_std_*` extern reads a `Bytes` argument in place (zero copy) for the duration of
/// its call; no runtime call may run in between.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_bytes_data(handle: i64) -> i64 {
    with_state(|st| st.bytes.get(&handle).map_or(0, |buf| buf_data_addr(buf)))
}

// @sace-calls ffi_byte_slice
// @sace-calls mint_bytes
// @sace-calls trap_with
/// A fresh `Bytes` handle holding a copy of `ptr[0..len]` (a trusted stdlib extern's result).
/// `len == 0` is always valid (even with a null `ptr`); a negative length or a null non-empty
/// range traps ([`TrapCode::Bounds`], sticky error + `0`).
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_bytes_from_slice(ptr: *const u8, len: i64) -> i64 {
    // SAFETY: Caller's contract matches `ffi_byte_slice`.
    match unsafe { ffi_byte_slice(ptr, len) } {
        Some(data) => with_state(|st| mint_bytes(st, data.to_vec())),
        None => trap_with(TrapCode::Bounds),
    }
}

// @sace-calls ffi_byte_slice
// @sace-calls insert_string
// @sace-calls trap_with
/// A fresh, non-interned `String` handle holding a copy of the UTF-8 text `ptr[0..len]`, freed
/// by the scope-exit release like any dynamic string (`sal_rt_str_from_utf8` instead interns a
/// literal forever). Invalid UTF-8 traps ([`TrapCode::Cast`]); a negative length or a null
/// non-empty range traps ([`TrapCode::Bounds`]); both return `0`.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_str_from_utf8_owned(ptr: *const u8, len: i64) -> i64 {
    // SAFETY: Caller's contract matches `ffi_byte_slice`.
    match unsafe { ffi_byte_slice(ptr, len) } {
        Some(text) if std::str::from_utf8(text).is_ok() => with_state(|st| insert_string(st, text.to_vec())),
        Some(_) => trap_with(TrapCode::Cast),
        None => trap_with(TrapCode::Bounds),
    }
}
