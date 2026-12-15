//! Thin bindings to the SAL runtime's `String` / `Bytes` C ABI, and the safe wrappers every
//! stdlib subsystem uses instead. `unsafe` in `sal-stdlib-ffi` is confined to `rt_bridge`, narrow
//! POSIX/C-ABI shims (`flock`, `sigaction`, `clock_gettime`, `SyncSymbols`), and the
//! `#[unsafe(no_mangle)]` export attributes.
//!
//! The runtime is a per-thread handle store, so these calls are valid only on the thread that
//! runs the SAL code that called into the stdlib (every `sal_std_*` export is called that way).
//! A view (`sal_rt_*_data` + `sal_rt_*_len`) stays valid while the handle is live and the
//! runtime is not re-entered; the wrappers copy it out at once. A live handle never yields
//! address `0` (an empty buffer gets a real static byte), so `0` means "invalid handle".
//!
//! The `sal` binary and `libsal_rt.a` define these symbols; `libsal_stdlib_ffi.a` leaves them
//! undefined. `sal_rt_str_from_utf8_owned`, `sal_rt_bytes_data` and `sal_rt_bytes_from_slice`
//! are SAL 1.1.5 Wave 0A runtime entrypoints.

unsafe extern "C" {
    /// Address of the first byte of string `handle` (`0` if invalid).
    safe fn sal_rt_str_data(handle: i64) -> i64;
    /// Byte length of string `handle` (`0` if invalid).
    safe fn sal_rt_str_len(handle: i64) -> i64;
    /// A fresh, non-interned string handle owning a copy of the UTF-8 bytes `ptr[..len]`
    /// (`0` on failure). The caller owns the handle; SAL releases it at scope exit.
    fn sal_rt_str_from_utf8_owned(ptr: *const u8, len: i64) -> i64;
    /// Address of the first byte of byte buffer `handle` (`0` if invalid).
    safe fn sal_rt_bytes_data(handle: i64) -> i64;
    /// Byte length of byte buffer `handle` (`0` if invalid).
    safe fn sal_rt_bytes_len(handle: i64) -> i64;
    /// A fresh byte buffer handle owning a copy of `ptr[..len]` (`0` on failure).
    fn sal_rt_bytes_from_slice(ptr: *const u8, len: i64) -> i64;
    /// Marks byte buffer `handle` secret: its final release zeroes it (invalid: no-op).
    safe fn sal_rt_secret_scrub_bytes(handle: i64);
}

/// Copies the runtime view `(data, len)` out; `None` for an invalid handle (`data == 0`).
fn copy_view(data: i64, len: i64) -> Option<Vec<u8>> {
    let addr = usize::try_from(data).ok().filter(|a| *a != 0)?;
    let len = usize::try_from(len).ok().filter(|n| isize::try_from(*n).is_ok())?;
    let ptr = std::ptr::with_exposed_provenance::<u8>(addr);
    // SAFETY: `data` / `len` were just read from the runtime for one live handle on this thread;
    // the runtime keeps those `len` initialized bytes allocated and unmodified until the handle
    // is released or the runtime is re-entered, and neither happens before `to_vec` returns.
    let view = unsafe { std::slice::from_raw_parts(ptr, len) };
    Some(view.to_vec())
}

/// The text of SAL `String` handle `handle`; `None` if the handle is invalid or not UTF-8.
#[must_use]
pub fn read_sal_str(handle: i64) -> Option<String> {
    String::from_utf8(copy_view(sal_rt_str_data(handle), sal_rt_str_len(handle))?).ok()
}

/// The bytes of SAL `Bytes` handle `handle`; `None` if the handle is invalid.
#[must_use]
pub fn read_sal_bytes(handle: i64) -> Option<Vec<u8>> {
    copy_view(sal_rt_bytes_data(handle), sal_rt_bytes_len(handle))
}

/// A new owned (non-interned) SAL `String` holding `text`; `None` if the runtime refused it.
#[must_use]
pub fn make_sal_str(text: &str) -> Option<i64> {
    let len = i64::try_from(text.len()).ok()?;
    // SAFETY: `text` is a live, initialized UTF-8 buffer of exactly `len` bytes; the runtime
    // copies it before returning and keeps no pointer into it.
    let handle = unsafe { sal_rt_str_from_utf8_owned(text.as_ptr(), len) };
    (handle != 0).then_some(handle)
}

/// A new SAL `Bytes` buffer holding a copy of `data`; `None` if the runtime refused it.
#[must_use]
pub fn make_sal_bytes(data: &[u8]) -> Option<i64> {
    let len = i64::try_from(data.len()).ok()?;
    // SAFETY: `data` is a live, initialized buffer of exactly `len` bytes; the runtime copies
    // it before returning and keeps no pointer into it.
    let handle = unsafe { sal_rt_bytes_from_slice(data.as_ptr(), len) };
    (handle != 0).then_some(handle)
}

/// A new SAL `Bytes` buffer for a `Secret<Bytes>` result: marked secret before SAL code sees it,
/// so its final release zeroes the runtime copy. Zeroizing the Rust-side `data` stays the
/// caller's job.
#[must_use]
pub fn make_sal_secret_bytes(data: &[u8]) -> Option<i64> {
    let handle = make_sal_bytes(data)?;
    sal_rt_secret_scrub_bytes(handle);
    Some(handle)
}

/// The unit-test binary links no SAL runtime, so it gets a minimal stand-in with the same C ABI
/// (one byte store for strings and bytes; the flag marks secret buffers). Do not add `sal-native`
/// as a dev-dependency of this crate: its real exports would clash with these.
#[cfg(test)]
mod fake_rt {
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    thread_local! {
        static STORE: RefCell<BTreeMap<i64, (Vec<u8>, bool)>> = const { RefCell::new(BTreeMap::new()) };
        static NEXT: Cell<i64> = const { Cell::new(1) };
    }

    static EMPTY: [u8; 1] = [0];

    fn data_of(handle: i64) -> i64 {
        STORE.with_borrow(|s| {
            s.get(&handle).map_or(0, |(b, _)| {
                let ptr = if b.is_empty() { EMPTY.as_ptr() } else { b.as_ptr() };
                i64::try_from(ptr.expose_provenance()).unwrap_or(0)
            })
        })
    }

    fn len_of(handle: i64) -> i64 {
        STORE.with_borrow(|s| s.get(&handle).map_or(0, |(b, _)| i64::try_from(b.len()).unwrap_or(0)))
    }

    /// Stores a copy of `bytes`; the fake runtime refuses (`0`) buffers starting with `0xFF`.
    pub(super) fn store(bytes: &[u8]) -> i64 {
        if bytes.first() == Some(&0xFF) {
            return 0;
        }
        let handle = NEXT.replace(NEXT.get() + 1);
        STORE.with_borrow_mut(|s| s.insert(handle, (bytes.to_vec(), false)));
        handle
    }

    /// Whether `handle` is live and marked secret.
    pub(super) fn is_secret(handle: i64) -> bool {
        STORE.with_borrow(|s| s.get(&handle).is_some_and(|(_, secret)| *secret))
    }

    unsafe fn copy_in(ptr: *const u8, len: i64) -> i64 {
        let Ok(len) = usize::try_from(len) else { return 0 };
        // SAFETY: the caller passes a live buffer of `len` bytes (see `rt_bridge` wrappers).
        store(unsafe { std::slice::from_raw_parts(ptr, len) })
    }

    #[unsafe(no_mangle)]
    extern "C" fn sal_rt_str_data(handle: i64) -> i64 {
        data_of(handle)
    }

    #[unsafe(no_mangle)]
    extern "C" fn sal_rt_str_len(handle: i64) -> i64 {
        len_of(handle)
    }

    #[unsafe(no_mangle)]
    extern "C" fn sal_rt_bytes_data(handle: i64) -> i64 {
        data_of(handle)
    }

    #[unsafe(no_mangle)]
    extern "C" fn sal_rt_bytes_len(handle: i64) -> i64 {
        len_of(handle)
    }

    #[unsafe(no_mangle)]
    unsafe extern "C" fn sal_rt_str_from_utf8_owned(ptr: *const u8, len: i64) -> i64 {
        // SAFETY: forwarded caller contract.
        unsafe { copy_in(ptr, len) }
    }

    #[unsafe(no_mangle)]
    unsafe extern "C" fn sal_rt_bytes_from_slice(ptr: *const u8, len: i64) -> i64 {
        // SAFETY: forwarded caller contract.
        unsafe { copy_in(ptr, len) }
    }

    #[unsafe(no_mangle)]
    extern "C" fn sal_rt_secret_scrub_bytes(handle: i64) {
        STORE.with_borrow_mut(|s| {
            if let Some((_, secret)) = s.get_mut(&handle) {
                *secret = true;
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::{fake_rt, make_sal_bytes, make_sal_secret_bytes, make_sal_str, read_sal_bytes, read_sal_str};

    // @sace-calls sal_rt_str_data
    // @sace-calls sal_rt_str_len
    // @sace-calls sal_rt_str_from_utf8_owned
    #[test]
    fn strings_round_trip_including_empty_and_non_ascii() {
        for text in ["", "a", "héllo, 世界 🦀", "line\nbreak\0nul"] {
            let handle = make_sal_str(text);
            assert!(handle.is_some_and(|h| h > 0), "{text:?}");
            assert_eq!(handle.and_then(read_sal_str).as_deref(), Some(text));
        }
    }

    // @sace-calls sal_rt_bytes_data
    // @sace-calls sal_rt_bytes_len
    // @sace-calls sal_rt_bytes_from_slice
    #[test]
    fn bytes_round_trip_and_non_utf8_is_bytes_only() {
        let raw = [0x00_u8, 0xC3, 0x28, 0x80, 0x7F];
        let handle = make_sal_bytes(&raw);
        assert_eq!(handle.and_then(read_sal_bytes).as_deref(), Some(&raw[..]));
        assert_eq!(handle.and_then(read_sal_str), None, "invalid UTF-8 is not a String");
        assert_eq!(make_sal_bytes(&[]).and_then(read_sal_bytes), Some(Vec::new()));
    }

    #[test]
    fn invalid_handles_and_refusals_are_none() {
        for handle in [0, -1, i64::MAX] {
            assert_eq!(read_sal_str(handle), None);
            assert_eq!(read_sal_bytes(handle), None);
        }
        assert_eq!(make_sal_bytes(&[0xFF, 1]), None, "a refused allocation is not handle 0");
        assert_eq!(make_sal_secret_bytes(&[0xFF]), None);
    }

    // @sace-calls sal_rt_secret_scrub_bytes
    // @sace-calls is_secret
    // @sace-calls store
    #[test]
    fn secret_bytes_are_marked_before_they_are_returned() {
        let plain = make_sal_bytes(b"public");
        assert!(plain.is_some_and(|h| !fake_rt::is_secret(h)));
        let secret = make_sal_secret_bytes(b"k3y");
        assert!(secret.is_some_and(fake_rt::is_secret));
        assert_eq!(secret.and_then(read_sal_bytes).as_deref(), Some(&b"k3y"[..]));
        assert!(fake_rt::store(b"x") > 0);
    }
}
