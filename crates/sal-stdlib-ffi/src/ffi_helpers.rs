#![forbid(unsafe_code)]
//! Shared safe FFI glue across hosted stdlib subsystems: OS error mapping, `rt_bridge`
//! out-parameter delivery, non-empty NUL-free path/name decoding, monotonic deadlines, and
//! bounded exponential back-off polling for non-blocking sockets and child processes.

use crate::handles::{
    ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_LIMIT, ERR_NOT_FOUND, ERR_OK, ERR_PERMISSION, ERR_TIMEOUT,
    HandleTable,
};
use crate::rt_bridge::{make_sal_bytes, make_sal_secret_bytes, make_sal_str, read_sal_str};
use std::io::{self, ErrorKind};
use std::path::PathBuf;
use std::thread;
use std::time::{Duration, Instant};
use zeroize::Zeroizing;

/// First sleep of a [`Backoff`].
const POLL_MIN: Duration = Duration::from_millis(1);

/// Longest sleep of a [`Backoff`] (the worst-case extra latency of a polled wait).
const POLL_MAX: Duration = Duration::from_millis(10);

/// The stable [`crate::handles`] status of an operating-system error.
#[must_use]
pub fn io_status(err: &io::Error) -> i32 {
    match err.raw_os_error() {
        Some(libc::EACCES | libc::EPERM | libc::EROFS) => return ERR_PERMISSION,
        Some(libc::ENAMETOOLONG | libc::EFBIG | libc::EMFILE | libc::ENFILE | libc::ELOOP) => return ERR_LIMIT,
        Some(libc::ENOTDIR) => return ERR_NOT_FOUND,
        Some(libc::EISDIR | libc::EINVAL) => return ERR_INVALID_ARG,
        _ => {}
    }
    match err.kind() {
        ErrorKind::NotFound => ERR_NOT_FOUND,
        ErrorKind::PermissionDenied => ERR_PERMISSION,
        ErrorKind::TimedOut | ErrorKind::WouldBlock => ERR_TIMEOUT,
        ErrorKind::InvalidInput | ErrorKind::InvalidData => ERR_INVALID_ARG,
        ErrorKind::BrokenPipe
        | ErrorKind::ConnectionReset
        | ErrorKind::ConnectionAborted
        | ErrorKind::NotConnected
        | ErrorKind::UnexpectedEof
        | ErrorKind::WriteZero => ERR_EOF,
        _ => ERR_IO,
    }
}

/// A SAL `String` argument that must be a non-empty path or program name without NUL bytes.
#[must_use]
pub(crate) fn read_name(handle: i64) -> Option<String> {
    read_sal_str(handle).filter(|s| !s.is_empty() && !s.contains('\0'))
}

// @sace-calls read_name
/// The path named by SAL `String` handle `handle`; `None` for invalid, empty or NUL-containing.
#[must_use]
pub fn sal_path(handle: i64) -> Option<PathBuf> {
    read_name(handle).map(PathBuf::from)
}

/// Stores a fresh owned SAL `String` holding `text` through `slot` (`ERR_LIMIT` if refused).
pub(crate) fn put_str(slot: &mut i64, text: &str) -> i32 {
    match make_sal_str(text) {
        Some(handle) => {
            *slot = handle;
            ERR_OK
        }
        None => ERR_LIMIT,
    }
}

/// Stores a fresh SAL `Bytes` buffer holding `data` through `slot` (`ERR_LIMIT` if refused).
pub(crate) fn put_bytes(slot: &mut i64, data: &[u8]) -> i32 {
    match make_sal_bytes(data) {
        Some(handle) => {
            *slot = handle;
            ERR_OK
        }
        None => ERR_LIMIT,
    }
}

/// Stores `value` through `out`: `ERR_OK`, or the error / `ERR_INVALID_ARG` for a null `out`.
pub(crate) fn deliver_int(out: Option<&mut i64>, value: Result<i64, i32>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match value {
        Ok(v) => {
            *slot = v;
            ERR_OK
        }
        Err(code) => code,
    }
}

// @sace-calls deliver_int
/// Returns public `data` as a fresh SAL `Bytes` through `out` (`ERR_LIMIT` if refused).
pub(crate) fn deliver_bytes(out: Option<&mut i64>, data: Result<Vec<u8>, i32>) -> i32 {
    deliver_int(out, data.and_then(|d| make_sal_bytes(&d).ok_or(ERR_LIMIT)))
}

// @sace-calls deliver_int
/// Returns secret `data` as a fresh scrub-on-release SAL `Secret<Bytes>` through `out`; the
/// Rust copy is zeroized when `data` drops.
pub(crate) fn deliver_secret(out: Option<&mut i64>, data: Result<Zeroizing<Vec<u8>>, i32>) -> i32 {
    deliver_int(out, data.and_then(|d| make_sal_secret_bytes(&d).ok_or(ERR_LIMIT)))
}

/// The status of a unit result: `ERR_OK` or its error code.
pub(crate) fn status(res: Result<(), i32>) -> i32 {
    res.err().unwrap_or(ERR_OK)
}

/// A monotonic deadline `ms` milliseconds from now; `None` (wait forever) for `ms <= 0` or a
/// deadline past the clock's range.
pub(crate) fn deadline_after(ms: i64) -> Option<Instant> {
    let ms = u64::try_from(ms).ok().filter(|m| *m > 0)?;
    Instant::now().checked_add(Duration::from_millis(ms))
}

/// Exponential back-off for polled waits: sleeps 1 ms, doubling up to 10 ms, never past the
/// deadline.
pub(crate) struct Backoff {
    step: Duration,
}

impl Backoff {
    /// A fresh back-off starting at the shortest sleep.
    pub(crate) const fn new() -> Self {
        Self { step: POLL_MIN }
    }

    /// Sleeps one step and returns `true`, or returns `false` at once when `deadline` has
    /// passed (`None` never expires).
    pub(crate) fn pause(&mut self, deadline: Option<Instant>) -> bool {
        let mut nap = self.step;
        if let Some(end) = deadline {
            let now = Instant::now();
            if now >= end {
                return false;
            }
            nap = nap.min(end - now);
        }
        thread::sleep(nap);
        self.step = self.step.saturating_mul(2).min(POLL_MAX);
        true
    }
}

// @sace-calls io_status
/// Polls a non-blocking listener's `accept` until a peer connects, `handle` is removed from
/// `table` concurrently (`ERR_INVALID_HANDLE`), or `deadline` expires (`ERR_TIMEOUT`).
pub(crate) fn poll_accept<T, S>(
    table: &HandleTable<T>,
    handle: i64,
    deadline: Option<Instant>,
    mut try_accept: impl FnMut() -> io::Result<S>,
) -> Result<S, i32> {
    let mut backoff = Backoff::new();
    loop {
        match try_accept() {
            Ok(sock) => return Ok(sock),
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            Err(err) if err.kind() == ErrorKind::WouldBlock => {
                if !table.contains(handle) {
                    return Err(ERR_INVALID_HANDLE);
                }
                if !backoff.pause(deadline) {
                    return Err(ERR_TIMEOUT);
                }
            }
            Err(err) => return Err(io_status(&err)),
        }
    }
}
