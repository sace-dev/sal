//! `stdlib::ipc`: Unix-domain stream sockets behind the linear SAL records `UnixListener` and
//! `UnixStream`.

use crate::ffi_helpers::{self, deadline_after, poll_accept, put_bytes, read_name};
use crate::handles::{ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, HandleTable};
use crate::rt_bridge::read_sal_bytes;
use std::io::{self, ErrorKind, Read, Write};
use std::net::Shutdown;
use std::os::unix::fs::{FileTypeExt, MetadataExt};
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Duration;

/// Largest single `unixRead` request; bigger `max_bytes` values are clamped to it.
pub const IPC_MAX_READ: i64 = 16 * 1024 * 1024;

/// A bound listener and the identity of the socket file it created.
struct BoundListener {
    sock: UnixListener,
    path: PathBuf,
    dev: u64,
    ino: u64,
}

impl Drop for BoundListener {
    /// Removes the socket file if it is still the one this listener created.
    fn drop(&mut self) {
        let ours = std::fs::symlink_metadata(&self.path)
            .is_ok_and(|m| m.file_type().is_socket() && m.dev() == self.dev && m.ino() == self.ino);
        if ours {
            let _ = std::fs::remove_file(&self.path);
        }
    }
}

static LISTENERS: HandleTable<Arc<BoundListener>> = HandleTable::new();
static STREAMS: HandleTable<Arc<UnixStream>> = HandleTable::new();

/// Binds a non-blocking listener at `path`, removing the socket file again if setup fails.
fn ipc_bind(path: PathBuf) -> io::Result<BoundListener> {
    let sock = UnixListener::bind(&path)?;
    match sock.set_nonblocking(true).and_then(|()| std::fs::symlink_metadata(&path)) {
        Ok(meta) => Ok(BoundListener { sock, path, dev: meta.dev(), ino: meta.ino() }),
        Err(err) => {
            drop(sock);
            let _ = std::fs::remove_file(&path);
            Err(err)
        }
    }
}

// @sace-calls ipc_bind
// @sace-calls read_name
/// Binds a Unix-domain listener at the SAL `String` `path`, which must not exist yet.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_bind(path: i64, out: Option<&mut i64>) -> i32 {
    let (Some(slot), Some(path)) = (out, read_name(path)) else { return ERR_INVALID_ARG };
    match ipc_bind(PathBuf::from(path)) {
        Ok(bound) => LISTENERS.insert_out(Arc::new(bound), slot),
        Err(err) => ffi_helpers::io_status(&err),
    }
}

// @sace-calls poll_accept
// @sace-calls deadline_after
/// Accepts one connection, waiting at most `timeout_ms` (`<= 0`: until one arrives).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_accept(listener: i64, timeout_ms: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(bound) = LISTENERS.with(listener, Arc::clone) else { return ERR_INVALID_HANDLE };
    // Some platforms let the accepted socket inherit `O_NONBLOCK`.
    let accepted = poll_accept(&LISTENERS, listener, deadline_after(timeout_ms), || {
        let (stream, _) = bound.sock.accept()?;
        stream.set_nonblocking(false)?;
        Ok(stream)
    });
    match accepted {
        Ok(stream) => STREAMS.insert_out(Arc::new(stream), slot),
        Err(code) => code,
    }
}

/// Closes a listener; its socket file disappears once no `accept` is still using it.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_listener_close(listener: i64) -> i32 {
    LISTENERS.remove_status(listener)
}

// @sace-calls read_name
/// Connects to the listener at the SAL `String` `path`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_connect(path: i64, out: Option<&mut i64>) -> i32 {
    let (Some(slot), Some(path)) = (out, read_name(path)) else { return ERR_INVALID_ARG };
    match UnixStream::connect(path) {
        Ok(stream) => STREAMS.insert_out(Arc::new(stream), slot),
        Err(err) => ffi_helpers::io_status(&err),
    }
}

/// A socket timeout: `None` (block) for `ms <= 0`.
fn ipc_timeout(ms: i64) -> Option<Duration> {
    u64::try_from(ms).ok().filter(|m| *m > 0).map(Duration::from_millis)
}

// @sace-calls ipc_timeout
/// Sets the read and write timeouts of a stream (`<= 0`: block forever). A read or write that
/// times out returns `ERR_TIMEOUT`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_set_timeout(stream: i64, read_ms: i64, write_ms: i64) -> i32 {
    let Some(sock) = STREAMS.with(stream, Arc::clone) else { return ERR_INVALID_HANDLE };
    match sock.set_read_timeout(ipc_timeout(read_ms)).and_then(|()| sock.set_write_timeout(ipc_timeout(write_ms))) {
        Ok(()) => ERR_OK,
        Err(err) => ffi_helpers::io_status(&err),
    }
}

/// One `read(2)` of at most `max_bytes` (clamped to [`IPC_MAX_READ`], must be positive).
fn ipc_read(stream: i64, max_bytes: i64) -> Result<Vec<u8>, i32> {
    let want = usize::try_from(max_bytes.min(IPC_MAX_READ)).ok().filter(|n| *n > 0).ok_or(ERR_INVALID_ARG)?;
    let sock = STREAMS.with(stream, Arc::clone).ok_or(ERR_INVALID_HANDLE)?;
    let mut buf = vec![0_u8; want];
    loop {
        match (&*sock).read(&mut buf) {
            Ok(got) => {
                buf.truncate(got);
                return Ok(buf);
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            Err(err) => return Err(ffi_helpers::io_status(&err)),
        }
    }
}

// @sace-calls ipc_read
// @sace-calls put_bytes
/// Reads at most `max_bytes` (see [`ipc_read`]) into a fresh SAL `Bytes` (empty at end of
/// stream).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_read(stream: i64, max_bytes: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match ipc_read(stream, max_bytes) {
        Ok(data) => put_bytes(slot, &data),
        Err(code) => code,
    }
}

/// Writes all of `data` to `sock`; the bytes written and the status of the first failure.
fn ipc_write_all(sock: &UnixStream, data: &[u8]) -> (usize, i32) {
    let mut done = 0;
    while let Some(rest) = data.get(done..).filter(|r| !r.is_empty()) {
        match (&*sock).write(rest) {
            Ok(0) => return (done, ERR_EOF),
            Ok(n) => done += n,
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            Err(err) => return (done, ffi_helpers::io_status(&err)),
        }
    }
    (done, ERR_OK)
}

// @sace-calls ipc_write_all
/// Writes every byte of the SAL `Bytes` `data`. `out_written` receives the byte count, also on
/// failure (a timeout or a closed peer after a partial write).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_write(stream: i64, data: i64, out_written: Option<&mut i64>) -> i32 {
    let (Some(slot), Some(bytes)) = (out_written, read_sal_bytes(data)) else { return ERR_INVALID_ARG };
    let Some(sock) = STREAMS.with(stream, Arc::clone) else { return ERR_INVALID_HANDLE };
    let (done, status) = ipc_write_all(&sock, &bytes);
    *slot = i64::try_from(done).unwrap_or(i64::MAX);
    status
}

/// Half-closes a stream (`Shutdown::Write`): the peer reads end of stream, replies still flow.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_shutdown_write(stream: i64) -> i32 {
    let Some(sock) = STREAMS.with(stream, Arc::clone) else { return ERR_INVALID_HANDLE };
    match sock.shutdown(Shutdown::Write) {
        Ok(()) => ERR_OK,
        Err(err) => ffi_helpers::io_status(&err),
    }
}

/// Closes a stream. Both directions are shut down first, so a read blocked on another thread
/// wakes with end of stream instead of keeping the socket alive.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_unix_stream_close(stream: i64) -> i32 {
    let Some(sock) = STREAMS.remove(stream) else { return ERR_INVALID_HANDLE };
    let _ = sock.shutdown(Shutdown::Both);
    ERR_OK
}

/// Live `UnixListener` plus `UnixStream` handles (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_ipc_open_count() -> i64 {
    LISTENERS.live_count().saturating_add(STREAMS.live_count())
}
