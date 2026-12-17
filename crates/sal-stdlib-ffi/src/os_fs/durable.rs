#![forbid(unsafe_code)]
//! Database/WAL-grade `stdlib::fs` primitives: open file and directory handles (wrapped in SAL
//! by the linear `must record File` / `must record Dir`), positioned I/O and explicit durability.
//!
//! Durability is never overstated. [`SyncStrength::Ordered`] is `File::sync_data` and
//! [`SyncStrength::PowerLoss`] is `File::sync_all`. Rust's `std` implements both as
//! `fcntl(F_FULLFSYNC)` on Apple targets (a drive-cache flush, so even `Ordered` achieves
//! [`Achieved::PowerLoss`] there), and as `fdatasync` / `fsync` on Linux and Android. On any
//! other target `PowerLoss` reports [`Achieved::Degraded`]: the call still ran, but this crate
//! cannot vouch that it reached stable storage. Every sync error is returned, never ignored.
//!
//! Positioned reads and writes use `FileExt::{read_exact_at, write_all_at}`, which retry
//! `EINTR` and short transfers internally. A read that would cross end-of-file fails with
//! `ERR_EOF` and returns nothing. Mutating calls are serialized per file (by device and inode,
//! across every handle of this process, see [`super::fs_handles`]), so `append_all` is atomic
//! with respect to `write_all_at` / `truncate` through any handle (other processes need a
//! `FileLock`). Files and directories are opened `O_NONBLOCK`, so a FIFO is refused at once.

use super::fs_handles::{self, FsHandle, FsKind};
use crate::ffi_helpers::io_status;
use crate::handles::{ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_LIMIT};
use std::cell::Cell;
use std::fs::{File, OpenOptions};
use std::io;
use std::os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt};
use std::path::Path;
use std::sync::{Arc, Mutex, PoisonError};

/// Largest single `read_exact_at` (1 GiB): a larger read is `ERR_LIMIT`.
pub const MAX_READ_BYTES: u64 = 1 << 30;

/// Whether `File::sync_all` on this target is a power-loss barrier this crate vouches for.
pub const POWER_LOSS_CERTIFIED: bool = cfg!(any(target_os = "linux", target_os = "android", target_vendor = "apple"));

/// Whether `File::sync_data` on this target is `F_FULLFSYNC` (Apple) rather than `fdatasync`.
pub const DATA_SYNC_IS_FULL: bool = cfg!(target_vendor = "apple");

/// What a caller asks a sync to guarantee.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyncStrength {
    /// Write ordering / data durability (`fdatasync`, or `F_FULLFSYNC` on Apple).
    Ordered,
    /// Survives power loss (`F_FULLFSYNC` on Apple, `fsync` on Linux).
    PowerLoss,
}

impl SyncStrength {
    /// The strength of SAL code `code` (`0` = `Ordered`, `1` = `PowerLoss`).
    #[must_use]
    pub const fn from_code(code: i64) -> Option<Self> {
        match code {
            0 => Some(Self::Ordered),
            1 => Some(Self::PowerLoss),
            _ => None,
        }
    }
}

/// What a sync actually achieved; ordered weakest first.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Achieved {
    /// `PowerLoss` was asked for, but this target is not certified (see [`POWER_LOSS_CERTIFIED`]).
    Degraded,
    /// Ordered / data-durable, not a certified power-loss barrier.
    Ordered,
    /// A certified power-loss barrier.
    PowerLoss,
}

impl Achieved {
    /// The SAL code of `self` (`0` = `Ordered`, `1` = `PowerLoss`, `2` = `Degraded`).
    #[must_use]
    pub const fn code(self) -> i64 {
        match self {
            Self::Ordered => 0,
            Self::PowerLoss => 1,
            Self::Degraded => 2,
        }
    }
}

/// What asking for `strength` achieves on a target with the given sync guarantees.
#[must_use]
pub const fn achieved_for(strength: SyncStrength, certified: bool, data_sync_is_full: bool) -> Achieved {
    match strength {
        SyncStrength::PowerLoss if certified => Achieved::PowerLoss,
        SyncStrength::PowerLoss => Achieved::Degraded,
        SyncStrength::Ordered if data_sync_is_full => Achieved::PowerLoss,
        SyncStrength::Ordered => Achieved::Ordered,
    }
}

// @sace-calls achieved_for
/// Syncs `file` (a regular file or a directory) with `strength`; the error is never swallowed.
///
/// # Errors
///
/// The OS error of `sync_data` / `sync_all` (for example `EIO`, or `ENOTSUP` from a filesystem
/// without `F_FULLFSYNC`).
pub fn sync_file(file: &File, strength: SyncStrength) -> io::Result<Achieved> {
    match strength {
        SyncStrength::Ordered => file.sync_data()?,
        SyncStrength::PowerLoss => file.sync_all()?,
    }
    Ok(achieved_for(strength, POWER_LOSS_CERTIFIED, DATA_SYNC_IS_FULL))
}

thread_local! {
    /// Test hook: directory syncs on this thread still to fail with `EIO`.
    static FAIL_DIR_SYNCS: Cell<u32> = const { Cell::new(0) };
}

/// Makes the next directory sync on the calling thread fail with `EIO` (fault injection for
/// fail-closed tests; directory syncs on other threads are unaffected).
pub fn fail_next_dir_sync_for_test() {
    FAIL_DIR_SYNCS.with(|n| n.set(n.get().saturating_add(1)));
}

/// Clears every injected directory sync failure still pending on the calling thread.
pub fn reset_dir_sync_failures_for_test() {
    FAIL_DIR_SYNCS.with(|n| n.set(0));
}

/// Clears pending injected directory sync failures when created and again when dropped (also
/// while unwinding), so a failing test cannot leave a poisoned counter behind.
#[must_use = "the guard clears injected failures when dropped"]
pub struct DirSyncFaultGuard(());

impl Drop for DirSyncFaultGuard {
    // @sace-calls reset_dir_sync_failures_for_test
    fn drop(&mut self) {
        reset_dir_sync_failures_for_test();
    }
}

// @sace-calls reset_dir_sync_failures_for_test
/// A [`DirSyncFaultGuard`] for the calling thread (pending injected failures are cleared now).
pub fn dir_sync_fault_guard() -> DirSyncFaultGuard {
    reset_dir_sync_failures_for_test();
    DirSyncFaultGuard(())
}

// @sace-calls achieved_for
/// Syncs open directory `dir` with `strength` (honouring [`fail_next_dir_sync_for_test`]).
/// A directory is always synced with `sync_all` (`fsync` / `F_FULLFSYNC`): `fdatasync` may
/// skip the metadata that holds its entries. The result is still reported for `strength`.
///
/// # Errors
///
/// The sync's OS error, or an injected `EIO`.
pub fn sync_dir_file(dir: &File, strength: SyncStrength) -> io::Result<Achieved> {
    if FAIL_DIR_SYNCS.with(|n| n.replace(n.get().saturating_sub(1))) > 0 {
        return Err(io::Error::from_raw_os_error(libc::EIO));
    }
    dir.sync_all()?;
    Ok(achieved_for(strength, POWER_LOSS_CERTIFIED, DATA_SYNC_IS_FULL))
}

/// Opens directory `path` (following links) for syncing; a non-directory is `InvalidInput`.
/// The open is `O_NONBLOCK`, so a FIFO is refused at once instead of waiting for a writer.
///
/// # Errors
///
/// The open / metadata error, or `InvalidInput` when `path` is not a directory.
pub fn open_dir_file(path: &Path) -> io::Result<File> {
    let dir = OpenOptions::new().read(true).custom_flags(libc::O_NONBLOCK).open(path)?;
    if !dir.metadata()?.is_dir() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    Ok(dir)
}

/// The `(device, inode)` identity of an open file or directory.
///
/// # Errors
///
/// The `fstat` error.
pub fn file_identity(file: &File) -> io::Result<(u64, u64)> {
    file.metadata().map(|m| (m.dev(), m.ino()))
}

/// One open `File` handle: the descriptor and the mutation gate it shares with every other open
/// handle on the same file (see [`fs_handles::inode_gate`]).
pub struct OpenFile {
    file: File,
    gate: Arc<Mutex<()>>,
}

// @sace-calls open_file_of
/// The live file of handle `h` (shared out as an `Arc`, so I/O never runs under the table lock).
fn file_of(h: i64) -> Result<Arc<OpenFile>, i32> {
    fs_handles::open_file_of(h)
}

// @sace-calls open_dir_of
/// The live directory of handle `h`.
pub(crate) fn dir_of(h: i64) -> Result<Arc<File>, i32> {
    fs_handles::open_dir_of(h)
}

/// A non-negative SAL `Int` as `u64`.
pub(crate) fn non_negative(v: i64) -> Result<u64, i32> {
    u64::try_from(v).map_err(|_| ERR_INVALID_ARG)
}

/// `offset + len` as a file position that still fits in a SAL `Int`.
pub(crate) fn end_of(offset: u64, len: usize) -> Result<u64, i32> {
    let end = u64::try_from(len).ok().and_then(|l| offset.checked_add(l)).ok_or(ERR_LIMIT)?;
    if i64::try_from(end).is_err() { Err(ERR_LIMIT) } else { Ok(end) }
}

/// A file length as a SAL `Int`.
fn sal_len(len: u64) -> Result<i64, i32> {
    i64::try_from(len).map_err(|_| ERR_LIMIT)
}

// @sace-calls io_status
// @sace-calls inode_gate
// @sace-calls insert_fs
/// Opens regular file `path` read-write (never truncating, `O_NONBLOCK`) and returns its handle;
/// `create` also creates a missing file. A directory, FIFO or device is `ERR_INVALID_ARG`.
///
/// # Errors
///
/// The open error as a [`crate::handles`] status, or `ERR_LIMIT` on handle exhaustion.
pub fn open_file(path: &Path, create: bool) -> Result<i64, i32> {
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(create).truncate(false).custom_flags(libc::O_NONBLOCK);
    let file = opts.open(path).map_err(|e| io_status(&e))?;
    let meta = file.metadata().map_err(|e| io_status(&e))?;
    if !meta.is_file() {
        return Err(ERR_INVALID_ARG);
    }
    let gate = fs_handles::inode_gate((meta.dev(), meta.ino()));
    fs_handles::insert_fs(FsHandle::File(Arc::new(OpenFile { file, gate })))
}

// @sace-calls remove_fs
/// Closes file `h`; a stale or double close (or a handle of another kind) is `ERR_INVALID_HANDLE`.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`.
pub fn close_file(h: i64) -> Result<(), i32> {
    fs_handles::remove_fs(h, FsKind::File).map(drop).ok_or(ERR_INVALID_HANDLE)
}

// @sace-calls file_of
// @sace-calls non_negative
// @sace-calls end_of
/// Exactly `len` bytes of file `h` starting at `offset`.
///
/// # Errors
///
/// `ERR_INVALID_ARG` for a negative argument, `ERR_LIMIT` past [`MAX_READ_BYTES`] or when the
/// buffer cannot be allocated, `ERR_EOF` when the range crosses end-of-file, else the read's OS
/// status.
pub fn read_exact_at(h: i64, offset: i64, len: i64) -> Result<Vec<u8>, i32> {
    let (offset, len) = (non_negative(offset)?, non_negative(len)?);
    if len > MAX_READ_BYTES {
        return Err(ERR_LIMIT);
    }
    let len = usize::try_from(len).map_err(|_| ERR_LIMIT)?;
    let end = end_of(offset, len)?;
    let of = file_of(h)?;
    if of.file.metadata().map_err(|e| io_status(&e))?.len() < end {
        return Err(ERR_EOF);
    }
    let mut buf = Vec::new();
    buf.try_reserve_exact(len).map_err(|_| ERR_LIMIT)?;
    buf.resize(len, 0_u8);
    match of.file.read_exact_at(&mut buf, offset) {
        Ok(()) => Ok(buf),
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => Err(ERR_EOF),
        Err(e) => Err(io_status(&e)),
    }
}

// @sace-calls file_of
// @sace-calls non_negative
// @sace-calls end_of
/// Writes all of `data` to file `h` at `offset` (extending the file when needed).
///
/// # Errors
///
/// `ERR_INVALID_ARG` for a negative offset, `ERR_LIMIT` when the end overflows, else the OS status.
pub fn write_all_at(h: i64, offset: i64, data: &[u8]) -> Result<(), i32> {
    let offset = non_negative(offset)?;
    end_of(offset, data.len())?;
    let of = file_of(h)?;
    let _gate = of.gate.lock().unwrap_or_else(PoisonError::into_inner);
    of.file.write_all_at(data, offset).map_err(|e| io_status(&e))
}

// @sace-calls file_of
// @sace-calls end_of
// @sace-calls sal_len
/// Appends all of `data` to file `h` and returns the offset it starts at.
///
/// # Errors
///
/// `ERR_LIMIT` when the end overflows, else the OS status.
pub fn append_all(h: i64, data: &[u8]) -> Result<i64, i32> {
    let of = file_of(h)?;
    let _gate = of.gate.lock().unwrap_or_else(PoisonError::into_inner);
    let start = of.file.metadata().map_err(|e| io_status(&e))?.len();
    end_of(start, data.len())?;
    of.file.write_all_at(data, start).map_err(|e| io_status(&e))?;
    sal_len(start)
}

// @sace-calls file_of
// @sace-calls non_negative
/// Truncates (or zero-extends) file `h` to `len` bytes.
///
/// # Errors
///
/// `ERR_INVALID_ARG` for a negative length, else the OS status.
pub fn truncate(h: i64, len: i64) -> Result<(), i32> {
    let len = non_negative(len)?;
    let of = file_of(h)?;
    let _gate = of.gate.lock().unwrap_or_else(PoisonError::into_inner);
    of.file.set_len(len).map_err(|e| io_status(&e))
}

// @sace-calls file_of
// @sace-calls sal_len
/// The current length of file `h`.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, or the `fstat` status.
pub fn file_len(h: i64) -> Result<i64, i32> {
    sal_len(file_of(h)?.file.metadata().map_err(|e| io_status(&e))?.len())
}

// @sace-calls file_of
// @sace-calls sync_file
/// Syncs file `h` with `strength` (see [`sync_file`]).
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, or the sync's OS status.
pub fn sync_handle(h: i64, strength: SyncStrength) -> Result<Achieved, i32> {
    sync_file(&file_of(h)?.file, strength).map_err(|e| io_status(&e))
}

// @sace-calls open_dir_file
// @sace-calls insert_fs
/// Opens directory `path` and returns its handle.
///
/// # Errors
///
/// The open status, `ERR_INVALID_ARG` for a non-directory, `ERR_LIMIT` on handle exhaustion.
pub fn open_dir(path: &Path) -> Result<i64, i32> {
    let dir = open_dir_file(path).map_err(|e| io_status(&e))?;
    fs_handles::insert_fs(FsHandle::Dir(Arc::new(dir)))
}

// @sace-calls dir_of
// @sace-calls sync_dir_file
/// Syncs directory `h` with `strength`.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, or the sync's OS status.
pub fn sync_dir(h: i64, strength: SyncStrength) -> Result<Achieved, i32> {
    let dir = dir_of(h)?;
    sync_dir_file(&dir, strength).map_err(|e| io_status(&e))
}

// @sace-calls open_dir_file
// @sace-calls sync_dir_file
/// Opens and syncs directory `path` with `strength` in one step.
///
/// # Errors
///
/// The open status, `ERR_INVALID_ARG` for a non-directory, or the sync's OS status.
pub fn sync_dir_path(path: &Path, strength: SyncStrength) -> Result<Achieved, i32> {
    let dir = open_dir_file(path).map_err(|e| io_status(&e))?;
    sync_dir_file(&dir, strength).map_err(|e| io_status(&e))
}

// @sace-calls remove_fs
/// Closes directory `h`; a stale or double close (or a handle of another kind) is
/// `ERR_INVALID_HANDLE`.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`.
pub fn close_dir(h: i64) -> Result<(), i32> {
    fs_handles::remove_fs(h, FsKind::Dir).map(drop).ok_or(ERR_INVALID_HANDLE)
}

// @sace-calls live_fs_count
/// `(open files, open directories)`, for zero-leak assertions.
#[must_use]
pub fn open_counts() -> (i64, i64) {
    (fs_handles::live_fs_count(FsKind::File), fs_handles::live_fs_count(FsKind::Dir))
}
