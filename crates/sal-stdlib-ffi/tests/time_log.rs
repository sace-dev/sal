//! `stdlib::time` / `stdlib::log` FFI (Wave 2A): monotonic and wall clocks, sleep clamping, the
//! deterministic log capture sink, the JIT registry, and the compile-time `Secret<T>` barrier on
//! `stdlib::log` (checked with the workspace `sal` binary when it has been built).
//!
//! The time / log exports never call the SAL runtime (the log line crosses as a `StrSlice`
//! view); `common::link_runtime` still links `sal-native` like every other test binary here.

mod common;

use sal_stdlib_ffi::stdlib_jit_symbols;
use sal_stdlib_ffi::time_log::{
    log_write_text, sal_std_log_captured_byte, sal_std_log_captured_len, sal_std_log_clear_captured, sal_std_log_set_capture,
    sal_std_log_write, sal_std_time_monotonic_ns, sal_std_time_sleep_ms, sal_std_time_unix_ms, take_captured_text,
};
use std::thread;

#[test]
fn monotonic_clock_never_goes_backwards_across_threads() {
    let workers: Vec<_> = (0..4)
        .map(|_| {
            thread::spawn(|| {
                let mut last = sal_std_time_monotonic_ns();
                for _ in 0..2_000 {
                    let now = sal_std_time_monotonic_ns();
                    assert!(now >= last && now >= 0, "{now} < {last}");
                    last = now;
                }
            })
        })
        .collect();
    for worker in workers {
        assert!(worker.join().is_ok());
    }
}

#[test]
fn sleep_waits_at_least_the_requested_time_and_clamps_non_positive() {
    let t0 = sal_std_time_monotonic_ns();
    assert_eq!(sal_std_time_sleep_ms(i64::MIN), 0);
    assert_eq!(sal_std_time_sleep_ms(0), 0);
    let t1 = sal_std_time_monotonic_ns();
    assert!(t1 - t0 < 50_000_000, "non-positive sleeps return at once");
    assert_eq!(sal_std_time_sleep_ms(15), 0);
    assert!(sal_std_time_monotonic_ns() - t1 >= 15_000_000);
}

#[test]
fn unix_ms_tracks_the_wall_clock() {
    let a = sal_std_time_unix_ms();
    let b = sal_std_time_unix_ms();
    assert!(a > 1_735_689_600_000, "after 2025-01-01: {a}");
    assert!(a < 4_102_444_800_000, "before 2100-01-01: {a}");
    assert!(b >= a && b - a < 5_000);
}

/// Writes `line` through the C ABI exactly as SAL passes a `StrSlice`.
fn write_view(level: i64, line: &[u8]) -> i64 {
    let len = i64::try_from(line.len()).unwrap_or(-1);
    // SAFETY: `line` is a live buffer of exactly `len` bytes for the whole call.
    unsafe { sal_std_log_write(level, line.as_ptr(), len) }
}

/// The captured text, read back byte by byte as `stdlib::log::captureTake` does.
fn captured_bytes() -> Vec<u8> {
    (0..sal_std_log_captured_len()).filter_map(|i| u8::try_from(sal_std_log_captured_byte(i)).ok()).collect()
}

// @sace-calls write_view
// @sace-calls captured_bytes
#[test]
fn captured_lines_are_exact_and_per_thread() {
    assert_eq!(sal_std_log_set_capture(1), 0);
    let line = b"{\"level\":\"info\",\"msg\":\"a\\\"b\"}";
    assert_eq!(write_view(2, line), 0);
    assert_eq!(write_view(2, &[0xC3, 0x28]), 2, "not UTF-8");
    assert_eq!(write_view(9, line), 2, "unknown level");
    assert_eq!(write_view(1, b""), 0, "an empty line is still one line");
    let other = thread::spawn(|| {
        assert_eq!(log_write_text(3, "other thread goes to stderr"), 0);
        (sal_std_log_captured_len(), take_captured_text())
    })
    .join();
    assert_eq!(other.ok(), Some((0, String::new())), "capture is per thread");
    let mut want = line.to_vec();
    want.extend_from_slice(b"\n\n");
    assert_eq!(captured_bytes(), want);
    assert_eq!(sal_std_log_clear_captured(), i64::try_from(want.len()).unwrap_or(-1));
    assert_eq!(sal_std_log_captured_len(), 0);
    assert_eq!(sal_std_log_set_capture(0), 1);
    assert_eq!(write_view(4, b"after capture: stderr"), 0);
    assert_eq!(take_captured_text(), "");
}

// @sace-calls stdlib_jit_symbols
// @sace-calls link_runtime
#[test]
fn time_and_log_exports_are_registered_for_the_jit() {
    common::link_runtime();
    let want = [
        "sal_std_time_monotonic_ns",
        "sal_std_time_unix_ms",
        "sal_std_time_sleep_ms",
        "sal_std_log_write",
        "sal_std_log_set_capture",
        "sal_std_log_captured_len",
        "sal_std_log_captured_byte",
        "sal_std_log_clear_captured",
    ];
    let symbols = stdlib_jit_symbols();
    for name in want {
        assert_eq!(symbols.iter().filter(|(n, a)| *n == name && !a.is_null()).count(), 1, "{name}");
    }
    let addr = symbols.iter().find(|(n, _)| *n == "sal_std_time_unix_ms").map(|(_, a)| *a);
    assert_eq!(addr, Some(sal_std_time_unix_ms as *const u8));
}

const SECRET_STRING_USER: &str = "function leak(s: Secret<String>) returns Unit effects [log, alloc]\ndo\n  let fs: List<stdlib::log::LogField> = listNew()\n  stdlib::log::info(stdlib::log::loggerNew(stdlib::log::Info, false), s, fs)\nend\n";
const SECRET_INT_USER: &str = "function leakInt(k: Secret<Int>) returns Unit effects [log, alloc]\ndo\n  let fs: List<stdlib::log::LogField> = listNew()\n  stdlib::log::info(stdlib::log::loggerNew(stdlib::log::Warn, true), k, fs)\nend\n";
const SECRET_FIELD_USER: &str = "function leakField(s: Secret<String>) returns Unit effects [log, alloc]\ndo\n  let mut fs: List<stdlib::log::LogField> = listNew()\n  listPush(fs, stdlib::log::field(\"token\", s))\n  stdlib::log::info(stdlib::log::loggerNew(stdlib::log::Info, false), \"login\", fs)\nend\n";
const PLAIN_USER: &str = "function fine(s: String) returns Unit effects [log, alloc]\ndo\n  let fs: List<stdlib::log::LogField> = listNew()\n  stdlib::log::info(stdlib::log::loggerNew(stdlib::log::Info, false), s, fs)\nend\n";

// @sace-calls sal_bin
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn secrets_cannot_flow_into_stdlib_log_at_compile_time() {
    let Some(sal) = common::sal_bin("time_log", None) else {
        return;
    };
    let (_d, plain_app) = common::TempDir::with_app("log_plain", PLAIN_USER);
    let (out, text) = common::run_sal(&sal, &["check", &plain_app.to_string_lossy()], None);
    assert!(out.status.success(), "plain strings may be logged:\n{text}");
    for (tag, user) in [("string", SECRET_STRING_USER), ("int", SECRET_INT_USER)] {
        let (_d, app) = common::TempDir::with_app(tag, user);
        let (out, text) = common::run_sal(&sal, &["check", &app.to_string_lossy()], None);
        assert!(!out.status.success(), "Secret<{tag}> into stdlib::log::info must be rejected:\n{text}");
        assert!(text.contains("information-flow violation: cannot pass `Secret<"), "{tag}: {text}");
        assert!(text.contains("into `stdlib::log::info` with effects [alloc, log]"), "{tag}: {text}");
    }
    let (_d, field_app) = common::TempDir::with_app("field", SECRET_FIELD_USER);
    let (out, text) = common::run_sal(&sal, &["check", &field_app.to_string_lossy()], None);
    assert!(!out.status.success() && text.contains("got `Secret<String>`"), "a secret field value is rejected too:\n{text}");
    eprintln!("checked the stdlib::log secret barrier with {}", sal.display());
}
