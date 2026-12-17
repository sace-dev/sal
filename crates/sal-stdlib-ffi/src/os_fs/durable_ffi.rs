//! C-ABI exports of the durable `stdlib::fs` primitives: `File` / `Dir` handles and positioned
//! I/O ([`super::durable`]), staged replacement and `write_atomic_durable` ([`super::staged`]).
//!
//! The logic lives in those `forbid(unsafe_code)` modules; this file only adds the
//! `#[unsafe(no_mangle)]` export shims. A `Result<_, Int32>` export checks its `out` slot before
//! doing anything, so a null `out` never opens (and leaks) a handle. Sync results are
//! `Achieved` codes: `0` = `Ordered`, `1` = `PowerLoss`, `2` = `Degraded`.

use super::durable::{self, SyncStrength};
use super::staged;
use crate::ffi_helpers::{self, put_bytes, status};
use crate::handles::{ERR_INVALID_ARG, ERR_OK};
use crate::rt_bridge::read_sal_bytes;
use std::path::PathBuf;

/// Runs `f` and stores its value through `out` (`ERR_INVALID_ARG` for a null `out`, untouched).
fn deliver(out: Option<&mut i64>, f: impl FnOnce() -> Result<i64, i32>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match f() {
        Ok(v) => {
            *slot = v;
            ERR_OK
        }
        Err(code) => code,
    }
}

/// The path named by SAL `String` handle `h`.
fn path_arg(h: i64) -> Result<PathBuf, i32> {
    ffi_helpers::sal_path(h).ok_or(ERR_INVALID_ARG)
}

/// The contents of SAL `Bytes` handle `h`.
fn bytes_arg(h: i64) -> Result<Vec<u8>, i32> {
    read_sal_bytes(h).ok_or(ERR_INVALID_ARG)
}

/// The sync strength of SAL code `code`.
fn strength_arg(code: i64) -> Result<SyncStrength, i32> {
    SyncStrength::from_code(code).ok_or(ERR_INVALID_ARG)
}

// @sace-calls deliver
// @sace-calls path_arg
// @sace-calls open_file
/// Opens regular file `path` read-write (`create != 0` also creates it); handle through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_open(path: i64, create: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::open_file(&path_arg(path)?, create != 0))
}

// @sace-calls close_file
// @sace-calls status
/// Closes file `h` (`ERR_INVALID_HANDLE` for a stale or double close).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_close(h: i64) -> i32 {
    status(durable::close_file(h))
}

// @sace-calls read_exact_at
// @sace-calls put_bytes
/// Exactly `len` bytes of file `h` at `offset` as fresh SAL `Bytes` (`ERR_EOF` past the end).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_read_exact_at(h: i64, offset: i64, len: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match durable::read_exact_at(h, offset, len) {
        Ok(data) => put_bytes(slot, &data),
        Err(code) => code,
    }
}

// @sace-calls bytes_arg
// @sace-calls write_all_at
// @sace-calls status
/// Writes all of SAL `Bytes` `data` to file `h` at `offset`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_write_all_at(h: i64, offset: i64, data: i64) -> i32 {
    status(bytes_arg(data).and_then(|d| durable::write_all_at(h, offset, &d)))
}

// @sace-calls deliver
// @sace-calls bytes_arg
// @sace-calls append_all
/// Appends SAL `Bytes` `data` to file `h`; the offset it starts at through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_append_all(h: i64, data: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::append_all(h, &bytes_arg(data)?))
}

// @sace-calls truncate
// @sace-calls status
/// Truncates (or zero-extends) file `h` to `len` bytes.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_truncate(h: i64, len: i64) -> i32 {
    status(durable::truncate(h, len))
}

// @sace-calls deliver
// @sace-calls file_len
/// The length of file `h` through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_len(h: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::file_len(h))
}

// @sace-calls deliver
// @sace-calls strength_arg
// @sace-calls sync_handle
/// Syncs file `h` with strength code `strength`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_sync(h: i64, strength: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::sync_handle(h, strength_arg(strength)?).map(durable::Achieved::code))
}

// @sace-calls open_counts
/// The number of open `File` handles (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_open_file_count() -> i64 {
    durable::open_counts().0
}

// @sace-calls deliver
// @sace-calls path_arg
// @sace-calls open_dir
/// Opens directory `path`; handle through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_dir_open(path: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::open_dir(&path_arg(path)?))
}

// @sace-calls deliver
// @sace-calls strength_arg
// @sace-calls sync_dir
/// Syncs directory `h` with strength code `strength`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_dir_sync(h: i64, strength: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::sync_dir(h, strength_arg(strength)?).map(durable::Achieved::code))
}

// @sace-calls deliver
// @sace-calls path_arg
// @sace-calls strength_arg
// @sace-calls sync_dir_path
/// Opens and syncs directory `path`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_dir_sync_path(path: i64, strength: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || durable::sync_dir_path(&path_arg(path)?, strength_arg(strength)?).map(durable::Achieved::code))
}

// @sace-calls close_dir
// @sace-calls status
/// Closes directory `h` (`ERR_INVALID_HANDLE` for a stale or double close).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_dir_close(h: i64) -> i32 {
    status(durable::close_dir(h))
}

// @sace-calls open_counts
/// The number of open `Dir` handles (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_open_dir_count() -> i64 {
    durable::open_counts().1
}

// @sace-calls deliver
// @sace-calls path_arg
// @sace-calls stage
/// Stages a replacement of `dest`; handle through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_stage(dest: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || staged::stage(&path_arg(dest)?))
}

// @sace-calls bytes_arg
// @sace-calls staged_write_at
// @sace-calls status
/// Writes SAL `Bytes` `data` at `offset` of staged write `h`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_staged_write_at(h: i64, offset: i64, data: i64) -> i32 {
    status(bytes_arg(data).and_then(|d| staged::staged_write_at(h, offset, &d)))
}

// @sace-calls bytes_arg
// @sace-calls staged_append
// @sace-calls status
/// Appends SAL `Bytes` `data` to staged write `h`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_staged_append(h: i64, data: i64) -> i32 {
    status(bytes_arg(data).and_then(|d| staged::staged_append(h, &d)))
}

// @sace-calls deliver
// @sace-calls strength_arg
// @sace-calls staged_sync
/// Syncs staged write `h`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_staged_sync(h: i64, strength: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || staged::staged_sync(h, strength_arg(strength)?).map(durable::Achieved::code))
}

// @sace-calls deliver
// @sace-calls staged_commit
/// Commits staged write `h` into directory `dir`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_staged_commit(h: i64, dir: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || staged::staged_commit(h, dir).map(durable::Achieved::code))
}

// @sace-calls staged_abort
// @sace-calls status
/// Aborts staged write `h`, removing its temp file.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_staged_abort(h: i64) -> i32 {
    status(staged::staged_abort(h))
}

// @sace-calls open_staged_count
/// The number of open staged writes (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_open_staged_count() -> i64 {
    staged::open_staged_count()
}

// @sace-calls deliver
// @sace-calls path_arg
// @sace-calls bytes_arg
// @sace-calls strength_arg
// @sace-calls write_atomic_durable
// @sace-calls io_status
/// Atomically and durably replaces `path` with SAL `Bytes` `data`; the achieved code through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_write_atomic_durable(path: i64, data: i64, strength: i64, out: Option<&mut i64>) -> i32 {
    deliver(out, || {
        let (path, data, strength) = (path_arg(path)?, bytes_arg(data)?, strength_arg(strength)?);
        staged::write_atomic_durable(&path, &data, strength).map(durable::Achieved::code).map_err(|e| ffi_helpers::io_status(&e))
    })
}

// @sace-calls fail_next_dir_sync_for_test
/// Test hook: the next directory sync on the calling thread fails with `EIO`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_fail_next_dir_sync_for_test() -> i32 {
    durable::fail_next_dir_sync_for_test();
    ERR_OK
}

// @sace-calls reset_dir_sync_failures_for_test
/// Test hook: clears every injected directory sync failure still pending on the calling thread.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_reset_dir_sync_failures_for_test() -> i32 {
    durable::reset_dir_sync_failures_for_test();
    ERR_OK
}
