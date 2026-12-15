//! `stdlib::os` exports: process arguments, environment, working directory, exit, stdio and the
//! async-signal-safe shutdown flag.
//!
//! [`sal_std_os_install_shutdown_handler`] installs one `sigaction` handler for `SIGINT` and
//! `SIGTERM` whose whole body is a relaxed store of `true` into a static [`AtomicBool`]: no heap
//! allocation, no lock, no libc call, so it is async-signal-safe. SAL services poll
//! [`sal_std_os_shutdown_requested`] from their main loop and shut down cleanly.

use crate::ffi_helpers;
use crate::handles::{ERR_EOF, ERR_INVALID_ARG, ERR_LIMIT, ERR_NOT_FOUND, ERR_OK};
use crate::rt_bridge::read_sal_str;
use std::ffi::OsString;
use std::io::{self, BufRead, Read, Write};
use std::sync::atomic::{AtomicBool, Ordering};

/// Set by the `SIGINT` / `SIGTERM` handler (or the test hook); never cleared by a signal.
static SHUTDOWN: AtomicBool = AtomicBool::new(false);

/// Longest accepted `stdin` line in bytes (without the newline).
pub const MAX_LINE_BYTES: usize = 1 << 20;

/// The number of process arguments, including the program name.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_arg_count() -> i64 {
    i64::try_from(std::env::args_os().count()).unwrap_or(i64::MAX)
}

// @sace-calls put_str
/// Process argument `idx` (`0` is the program name) through `out`; `ERR_INVALID_ARG` when `idx`
/// is out of range. Non-UTF-8 bytes are replaced with U+FFFD.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_arg_at(idx: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Ok(idx)) = (out, usize::try_from(idx)) else { return ERR_INVALID_ARG };
    match std::env::args_os().nth(idx) {
        Some(arg) => ffi_helpers::put_str(out, &arg.to_string_lossy()),
        None => ERR_INVALID_ARG,
    }
}

/// The value of environment variable `name`.
///
/// # Errors
///
/// `ERR_NOT_FOUND` if unset; `ERR_INVALID_ARG` for an empty name, a name holding `=` or NUL, or
/// a value that is not UTF-8.
pub fn env_value(name: &str) -> Result<String, i32> {
    if name.is_empty() || name.contains(['=', '\0']) {
        return Err(ERR_INVALID_ARG);
    }
    std::env::var_os(name).ok_or(ERR_NOT_FOUND).and_then(|v: OsString| v.into_string().map_err(|_| ERR_INVALID_ARG))
}

// @sace-calls env_value
// @sace-calls put_str
/// Environment variable `name` through `out` (see [`env_value`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_env_get(name: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Some(name)) = (out, read_sal_str(name)) else { return ERR_INVALID_ARG };
    match env_value(&name) {
        Ok(value) => ffi_helpers::put_str(out, &value),
        Err(code) => code,
    }
}

// @sace-calls io_status
// @sace-calls put_str
/// The current working directory through `out` (`ERR_INVALID_ARG` if it is not UTF-8).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_cwd(out: Option<&mut i64>) -> i32 {
    let Some(out) = out else { return ERR_INVALID_ARG };
    match std::env::current_dir() {
        Ok(dir) => dir.to_str().map_or(ERR_INVALID_ARG, |d| ffi_helpers::put_str(out, d)),
        Err(e) => ffi_helpers::io_status(&e),
    }
}

/// Flushes `stdout` / `stderr` and terminates the process with `code` (clamped to `i32`; the OS
/// keeps the low 8 bits). Never returns.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_exit(code: i64) -> i64 {
    let _ = io::stdout().flush();
    let _ = io::stderr().flush();
    let code = i32::try_from(code.clamp(i64::from(i32::MIN), i64::from(i32::MAX))).unwrap_or(1);
    std::process::exit(code)
}

// @sace-calls io_status
/// Writes all of `bytes` to `sink` and flushes it.
fn write_all_flush(mut sink: impl Write, bytes: &[u8]) -> Result<(), i32> {
    sink.write_all(bytes).and_then(|()| sink.flush()).map_err(|e| ffi_helpers::io_status(&e))
}

// @sace-calls write_all_flush
// @sace-calls status
/// Writes SAL `String` `data` to standard output and flushes it.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_stdout_write(data: i64) -> i32 {
    let Some(text) = read_sal_str(data) else { return ERR_INVALID_ARG };
    ffi_helpers::status(write_all_flush(io::stdout().lock(), text.as_bytes()))
}

// @sace-calls write_all_flush
// @sace-calls status
/// Writes SAL `String` `data` to standard error and flushes it.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_stderr_write(data: i64) -> i32 {
    let Some(text) = read_sal_str(data) else { return ERR_INVALID_ARG };
    ffi_helpers::status(write_all_flush(io::stderr().lock(), text.as_bytes()))
}

// @sace-calls io_status
/// Reads one line from `reader` without its `\n` / `\r\n` terminator (`Ok(None)` at end of
/// input). A last line without a newline is still returned.
///
/// # Errors
///
/// `ERR_LIMIT` for a line over [`MAX_LINE_BYTES`], `ERR_INVALID_ARG` for non-UTF-8 text, the
/// read error's status otherwise.
pub fn read_line_from(reader: &mut impl BufRead) -> Result<Option<String>, i32> {
    let mut buf = Vec::new();
    let limit = u64::try_from(MAX_LINE_BYTES + 2).unwrap_or(u64::MAX);
    let n = reader.take(limit).read_until(b'\n', &mut buf).map_err(|e| ffi_helpers::io_status(&e))?;
    if n == 0 {
        return Ok(None);
    }
    if buf.last() == Some(&b'\n') {
        buf.pop();
        if buf.last() == Some(&b'\r') {
            buf.pop();
        }
    }
    if buf.len() > MAX_LINE_BYTES {
        return Err(ERR_LIMIT);
    }
    String::from_utf8(buf).map(Some).map_err(|_| ERR_INVALID_ARG)
}

// @sace-calls read_line_from
// @sace-calls put_str
/// One line of standard input through `out`; `ERR_EOF` at end of input.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_stdin_read_line(out: Option<&mut i64>) -> i32 {
    let Some(out) = out else { return ERR_INVALID_ARG };
    match read_line_from(&mut io::stdin().lock()) {
        Ok(Some(line)) => ffi_helpers::put_str(out, &line),
        Ok(None) => ERR_EOF,
        Err(code) => code,
    }
}

/// The `SIGINT` / `SIGTERM` handler: one relaxed atomic store, nothing else (async-signal-safe).
extern "C" fn on_shutdown_signal(_signal: libc::c_int) {
    SHUTDOWN.store(true, Ordering::Relaxed);
}

// @sace-calls on_shutdown_signal
// @sace-calls io_status
/// Installs the shutdown-flag handler for `SIGINT` and `SIGTERM` (`SA_RESTART`, so blocking
/// reads resume instead of failing with `EINTR`). Idempotent.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_install_shutdown_handler() -> i32 {
    // SAFETY: `libc::sigaction` is a plain C struct of integers, a handler address and a
    // `sigset_t`; all-zero bytes are a valid value of every field.
    let mut action: libc::sigaction = unsafe { std::mem::zeroed() };
    action.sa_sigaction = on_shutdown_signal as *const () as libc::sighandler_t;
    action.sa_flags = libc::SA_RESTART;
    // SAFETY: `action.sa_mask` is a valid, exclusively borrowed `sigset_t`.
    if unsafe { libc::sigemptyset(&raw mut action.sa_mask) } != 0 {
        return ffi_helpers::io_status(&io::Error::last_os_error());
    }
    for signal in [libc::SIGINT, libc::SIGTERM] {
        // SAFETY: `action` is fully initialized and outlives the call; the old action is not
        // requested (null). The handler only performs an async-signal-safe atomic store.
        if unsafe { libc::sigaction(signal, &raw const action, std::ptr::null_mut()) } != 0 {
            return ffi_helpers::io_status(&io::Error::last_os_error());
        }
    }
    ERR_OK
}

/// `1` once `SIGINT` / `SIGTERM` arrived after [`sal_std_os_install_shutdown_handler`] (or the
/// test hook requested shutdown), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_shutdown_requested() -> i64 {
    i64::from(SHUTDOWN.load(Ordering::Relaxed))
}

/// Test hook: sets the shutdown flag exactly as a signal would. Returns `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_request_shutdown_for_test() -> i64 {
    SHUTDOWN.store(true, Ordering::Relaxed);
    0
}

/// Test hook: clears the shutdown flag. Returns `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_os_reset_shutdown_for_test() -> i64 {
    SHUTDOWN.store(false, Ordering::Relaxed);
    0
}
