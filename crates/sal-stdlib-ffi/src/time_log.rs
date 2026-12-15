//! Hosted `stdlib::time` and `stdlib::log` FFI exports (Wave 2A).
//!
//! * Time: `CLOCK_MONOTONIC` nanoseconds (clamped non-decreasing and non-negative),
//!   `CLOCK_REALTIME` Unix milliseconds, and an `EINTR`-safe millisecond sleep. Wall-clock time
//!   comes only from `clock_gettime`; this crate never reads `SystemTime`.
//! * Log: one already-formatted line per call, written with a single `write_all` of
//!   `line + "\n"` on the locked `stderr`, so concurrent writers never interleave inside a line.
//!   A per-thread capture sink (`sal_std_log_set_capture`, `sal_std_log_captured_len` / `_byte`) lets
//!   SAL tests assert exact log bytes without touching `stderr`.
//!
//! No export calls the SAL runtime (`rt_bridge`): log lines arrive as a `StrSlice` `(ptr, len)`
//! view and captured text is read back byte by byte, so every binary that links this crate
//! without `libsal_rt` (its own integration tests, `sal-cli` tests) still links. `unsafe` is
//! only `clock_gettime`, that one view read, and the `#[unsafe(no_mangle)]` attributes.

use crate::JitSymbol;
use crate::handles::{ERR_INVALID_ARG, ERR_IO, ERR_OK};
use std::cell::RefCell;
use std::io::Write;
use std::sync::atomic::{AtomicI64, Ordering};
use std::time::Duration;

/// Nanoseconds per millisecond.
const NS_PER_MS: i128 = 1_000_000;

/// Nanoseconds per second.
const NS_PER_SEC: i128 = 1_000_000_000;

/// Log levels `Trace` (0) through `Error` (4), as `stdlib::log::levelOrder` numbers them.
const MAX_LOG_LEVEL: i64 = 4;

/// The largest monotonic reading handed out so far (keeps readings non-decreasing).
static MONOTONIC_HIGH_WATER: AtomicI64 = AtomicI64::new(0);

thread_local! {
    /// `Some(text)` while this thread captures log lines instead of writing them to `stderr`.
    static CAPTURE: RefCell<Option<String>> = const { RefCell::new(None) };
}

/// `clock`'s current reading in nanoseconds; `None` if `clock_gettime` fails.
fn clock_ns(clock: libc::clockid_t) -> Option<i128> {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    // SAFETY: `ts` is a live, writable `timespec`; `clock_gettime` writes only into it and keeps
    // no pointer after returning.
    let rc = unsafe { libc::clock_gettime(clock, &raw mut ts) };
    (rc == 0).then(|| i128::from(ts.tv_sec) * NS_PER_SEC + i128::from(ts.tv_nsec))
}

/// `v` clamped into `0..=i64::MAX`.
fn clamp_non_negative(v: i128) -> i64 {
    i64::try_from(v.max(0)).unwrap_or(i64::MAX)
}

/// `v` saturated into `i64`.
fn saturate_i64(v: i128) -> i64 {
    i64::try_from(v).unwrap_or(if v < 0 { i64::MIN } else { i64::MAX })
}

// @sace-calls clock_ns
// @sace-calls clamp_non_negative
/// Monotonic nanoseconds (`CLOCK_MONOTONIC`): never negative and never smaller than an earlier
/// reading from any thread. A failing clock repeats the last reading.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_time_monotonic_ns() -> i64 {
    let now = clock_ns(libc::CLOCK_MONOTONIC).map_or(0, clamp_non_negative);
    let prev = MONOTONIC_HIGH_WATER.fetch_max(now, Ordering::AcqRel);
    prev.max(now)
}

// @sace-calls clock_ns
// @sace-calls saturate_i64
/// Wall-clock milliseconds since `1970-01-01T00:00:00Z` (`CLOCK_REALTIME`, floored); `0` if the
/// clock cannot be read.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_time_unix_ms() -> i64 {
    clock_ns(libc::CLOCK_REALTIME).map_or(0, |ns| saturate_i64(ns.div_euclid(NS_PER_MS)))
}

/// Sleeps `ms` milliseconds and returns `0`; `ms <= 0` returns at once. `std::thread::sleep`
/// restarts `nanosleep` with the remaining time after `EINTR`, so a signal never cuts it short.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_time_sleep_ms(ms: i64) -> i64 {
    if let Ok(ms) = u64::try_from(ms)
        && ms > 0
    {
        std::thread::sleep(Duration::from_millis(ms));
    }
    0
}

/// `line` plus a trailing newline (one is never doubled).
fn terminated(line: &str) -> String {
    let mut out = String::with_capacity(line.len() + 1);
    out.push_str(line);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out
}

/// Appends `text` to this thread's capture buffer; `false` when capture is off.
fn capture_push(text: &str) -> bool {
    CAPTURE.with_borrow_mut(|cap| cap.as_mut().map(|buf| buf.push_str(text)).is_some())
}

// @sace-calls terminated
// @sace-calls capture_push
/// Emits one formatted log line at `level` (`0..=4`): to the capture buffer when this thread
/// captures, else to `stderr` in one locked `write_all`. Returns `ERR_OK`, `ERR_INVALID_ARG`
/// (unknown level or not a UTF-8 string handle) or `ERR_IO`.
#[must_use]
pub fn log_write_text(level: i64, line: &str) -> i32 {
    if !(0..=MAX_LOG_LEVEL).contains(&level) {
        return ERR_INVALID_ARG;
    }
    let text = terminated(line);
    if capture_push(&text) {
        return ERR_OK;
    }
    let mut err = std::io::stderr().lock();
    match err.write_all(text.as_bytes()).and_then(|()| err.flush()) {
        Ok(()) => ERR_OK,
        Err(_) => ERR_IO,
    }
}

/// The UTF-8 text of the C view `(ptr, len)`; `None` for a null pointer, a negative length or
/// invalid UTF-8.
///
/// # Safety
/// A non-null `ptr` must point to `len` initialized bytes that stay unchanged during the call.
unsafe fn view_text(ptr: *const u8, len: i64) -> Option<String> {
    let len = usize::try_from(len).ok().filter(|n| isize::try_from(*n).is_ok())?;
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `ptr` is non-null and the caller guarantees `len` live initialized bytes; they
    // are copied out before returning.
    let view = unsafe { std::slice::from_raw_parts(ptr, len) };
    String::from_utf8(view.to_vec()).ok()
}

// @sace-calls view_text
// @sace-calls log_write_text
/// `stdlib::log` sink for SAL `extern function sal_std_log_write(level: Int, line: StrSlice)`:
/// a `read` `StrSlice` crosses the C ABI as `(ptr, len)`, so no SAL runtime call is needed and
/// this crate links without the runtime. Returns an error code (see [`log_write_text`]).
///
/// # Safety
/// `(line_ptr, line_len)` must be a live view of `line_len` bytes (SAL passes its string view).
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_std_log_write(level: i64, line_ptr: *const u8, line_len: i64) -> i64 {
    // SAFETY: forwarded caller contract.
    let line = unsafe { view_text(line_ptr, line_len) };
    i64::from(line.map_or(ERR_INVALID_ARG, |text| log_write_text(level, &text)))
}

/// Turns this thread's log capture on (`enabled != 0`, starting from an empty buffer) or off
/// (dropping anything not taken). Returns the previous state (`1` on, `0` off).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_log_set_capture(enabled: i64) -> i64 {
    let next = (enabled != 0).then(String::new);
    let prev = CAPTURE.with_borrow_mut(|cap| std::mem::replace(cap, next));
    i64::from(prev.is_some())
}

/// Takes the text captured on this thread so far (empty when capture is off) and clears the
/// buffer; capture stays as it was.
#[must_use]
pub fn take_captured_text() -> String {
    CAPTURE.with_borrow_mut(|cap| cap.as_mut().map(std::mem::take).unwrap_or_default())
}

/// Byte length of the text captured on this thread (`0` when capture is off).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_log_captured_len() -> i64 {
    CAPTURE.with_borrow(|cap| cap.as_ref().map_or(0, |buf| i64::try_from(buf.len()).unwrap_or(i64::MAX)))
}

/// Byte `index` of the captured text, or `-1` when `index` is out of range. SAL rebuilds the
/// text with these reads, so returning it needs no runtime string allocation from this crate.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_log_captured_byte(index: i64) -> i64 {
    let at = usize::try_from(index).ok();
    CAPTURE.with_borrow(|cap| {
        let byte = cap.as_ref().zip(at).and_then(|(buf, i)| buf.as_bytes().get(i).copied());
        byte.map_or(-1, i64::from)
    })
}

// @sace-calls take_captured_text
/// Clears the captured text (capture stays on or off); returns the number of bytes dropped.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_log_clear_captured() -> i64 {
    i64::try_from(take_captured_text().len()).unwrap_or(i64::MAX)
}

/// `sal_std_time_*` and `sal_std_log_*` JIT exports.
#[must_use]
pub(crate) fn time_log_jit_symbols() -> &'static [JitSymbol] {
    const SYMBOLS: &[JitSymbol] = jit_symbols![
        sal_std_time_monotonic_ns,
        sal_std_time_unix_ms,
        sal_std_time_sleep_ms,
        sal_std_log_write,
        sal_std_log_set_capture,
        sal_std_log_captured_len,
        sal_std_log_captured_byte,
        sal_std_log_clear_captured,
    ];
    SYMBOLS
}

#[cfg(test)]
mod tests {
    use super::{
        clamp_non_negative, log_write_text, sal_std_log_captured_byte, sal_std_log_captured_len, sal_std_log_clear_captured,
        sal_std_log_set_capture, sal_std_log_write, sal_std_time_monotonic_ns, sal_std_time_sleep_ms, sal_std_time_unix_ms,
        saturate_i64, take_captured_text, terminated, time_log_jit_symbols, view_text,
    };
    use crate::handles::{ERR_INVALID_ARG, ERR_OK};

    #[test]
    fn clamps_saturate_at_the_i64_bounds() {
        assert_eq!(clamp_non_negative(-5), 0);
        assert_eq!(clamp_non_negative(i128::from(i64::MAX) + 1), i64::MAX);
        assert_eq!(saturate_i64(i128::from(i64::MIN) - 1), i64::MIN);
        assert_eq!(saturate_i64(42), 42);
        assert_eq!(terminated("a"), "a\n");
        assert_eq!(terminated("a\n"), "a\n");
        assert_eq!(terminated(""), "\n");
    }

    #[test]
    fn clocks_are_sane_and_sleep_clamps() {
        let a = sal_std_time_monotonic_ns();
        assert_eq!(sal_std_time_sleep_ms(0), 0);
        assert_eq!(sal_std_time_sleep_ms(-7), 0);
        assert_eq!(sal_std_time_sleep_ms(2), 0);
        let b = sal_std_time_monotonic_ns();
        assert!(a >= 0 && b - a >= 2_000_000, "{a} {b}");
        assert!(sal_std_time_unix_ms() > 1_700_000_000_000, "after 2023-11-14");
    }

    // @sace-calls view_text
    #[test]
    fn views_reject_null_negative_and_non_utf8() {
        let ok = "héllo";
        let len = i64::try_from(ok.len()).unwrap_or(0);
        // SAFETY: each view below is a live local buffer of the given length (or rejected first).
        unsafe {
            assert_eq!(view_text(ok.as_ptr(), len).as_deref(), Some(ok));
            assert_eq!(view_text(ok.as_ptr(), 0).as_deref(), Some(""));
            assert_eq!(view_text(std::ptr::null(), 3), None);
            assert_eq!(view_text(ok.as_ptr(), -1), None);
            assert_eq!(view_text([0xC3_u8, 0x28].as_ptr(), 2), None);
        }
    }

    #[test]
    fn capture_round_trips_byte_by_byte() {
        assert_eq!(sal_std_log_captured_len(), 0, "off");
        assert_eq!(sal_std_log_set_capture(1), 0);
        let line = "lvl=info msg=\"héllo\"";
        let len = i64::try_from(line.len()).unwrap_or(0);
        // SAFETY: `line` is a live buffer of `len` bytes.
        unsafe {
            assert_eq!(sal_std_log_write(2, line.as_ptr(), len), i64::from(ERR_OK));
            assert_eq!(sal_std_log_write(5, line.as_ptr(), len), i64::from(ERR_INVALID_ARG));
            assert_eq!(sal_std_log_write(-1, line.as_ptr(), len), i64::from(ERR_INVALID_ARG));
            assert_eq!(sal_std_log_write(0, std::ptr::null(), 1), i64::from(ERR_INVALID_ARG));
        }
        assert_eq!(log_write_text(4, "second\n"), ERR_OK);
        let want = "lvl=info msg=\"héllo\"\nsecond\n";
        assert_eq!(sal_std_log_captured_len(), i64::try_from(want.len()).unwrap_or(0));
        let bytes: Vec<u8> = (0..sal_std_log_captured_len()).filter_map(|i| u8::try_from(sal_std_log_captured_byte(i)).ok()).collect();
        assert_eq!(bytes, want.as_bytes());
        assert_eq!(sal_std_log_captured_byte(-1), -1);
        assert_eq!(sal_std_log_captured_byte(sal_std_log_captured_len()), -1);
        assert_eq!(sal_std_log_clear_captured(), i64::try_from(want.len()).unwrap_or(0));
        assert_eq!(take_captured_text(), "", "clear empties the buffer");
        assert_eq!(sal_std_log_set_capture(0), 1);
        assert_eq!(take_captured_text(), "", "capture off yields empty text");
    }

    #[test]
    fn symbol_table_names_are_unique_and_prefixed() {
        let names: Vec<&str> = time_log_jit_symbols().iter().map(|(n, _)| *n).collect();
        let mut sorted = names.clone();
        sorted.sort_unstable();
        sorted.dedup();
        assert_eq!(sorted.len(), 8);
        assert!(names.iter().all(|n| n.starts_with("sal_std_time_") || n.starts_with("sal_std_log_")));
    }
}
