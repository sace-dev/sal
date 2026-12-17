#![forbid(unsafe_code)]
//! Crash-consistent staged replacement of one file, wrapped in SAL by the linear
//! `must record StagedWrite` / `must record SyncedWrite` pair: `stage` → `write_at` / `append`
//! → `sync` → `commit` (rename + directory sync), or `abort`.
//!
//! A staged write is a fresh `O_CREAT | O_EXCL` temp file `.sal_tmp_<pid>_<seq>` in the
//! destination's own directory. Both the temp file and the destination are kept as absolute
//! paths under the *canonical* destination directory, so a later `chdir` or a retargeted link
//! cannot move the commit, the abort or the cleanup somewhere else. [`Staged::commit`] is
//! fail-closed: it refuses a temp file with bytes written since its last sync, refuses a `Dir`
//! that is not the destination's directory (compared by device and inode), and returns the
//! directory sync's error instead of dropping it. Every refusal before the rename removes the
//! temp file. A directory sync error after the rename is still an error: the new contents are
//! visible but not known to be durable.

use super::durable::{self, Achieved, SyncStrength};
use super::fs::create_temp;
use super::fs_handles::{self, FsHandle, FsKind};
use crate::ffi_helpers::io_status;
use crate::handles::ERR_INVALID_HANDLE;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{FileExt, MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};

/// One staged replacement: the temp file, its destination and the destination directory.
pub struct Staged {
    tmp: PathBuf,
    dest: PathBuf,
    file: File,
    parent: (u64, u64),
    synced: Option<(SyncStrength, Achieved)>,
}

/// The directory (`.` for a bare name) and file name of `dest`; `InvalidInput` when `dest` has
/// no file name or names a directory (`..`, a trailing `/` or `/.`).
fn parent_of(dest: &Path) -> io::Result<(&Path, &OsStr)> {
    let raw = dest.as_os_str().as_bytes();
    if raw.ends_with(b"/") || raw.ends_with(b"/.") {
        return Err(refused());
    }
    let name = dest.file_name().ok_or_else(refused)?;
    let dir = match dest.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    Ok((dir, name))
}

/// `InvalidInput`, the refusal of a fail-closed check.
fn refused() -> io::Error {
    io::Error::from(io::ErrorKind::InvalidInput)
}

// @sace-calls file_identity
/// `Ok` when `canon` still names directory `parent` and `tmp` still names open temp `file`.
fn still_placed(canon: &Path, parent: (u64, u64), tmp: &Path, file: &File) -> io::Result<()> {
    let here = fs::metadata(canon).map(|m| (m.dev(), m.ino()))?;
    let temp = fs::symlink_metadata(tmp).map(|m| (m.dev(), m.ino()))?;
    if here != parent || temp != durable::file_identity(file)? {
        return Err(refused());
    }
    Ok(())
}

/// The permission bits to carry over from an existing regular-file destination `dest` (never
/// following a link); `None` when it does not exist or is not a regular file.
fn kept_mode(dest: &Path) -> io::Result<Option<u32>> {
    match fs::symlink_metadata(dest) {
        Ok(meta) if meta.is_dir() => Err(refused()),
        Ok(meta) => Ok(meta.is_file().then(|| meta.permissions().mode() & 0o777)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

impl Staged {
    // @sace-calls parent_of
    // @sace-calls open_dir_file
    // @sace-calls file_identity
    // @sace-calls kept_mode
    // @sace-calls create_temp
    // @sace-calls still_placed
    /// Stages a replacement of `dest` and returns it with the open destination directory. The
    /// directory is canonicalized and opened first, so an unreadable directory fails before
    /// anything is written. A replaced regular file's permission bits carry over to the temp
    /// file, which never has wider permissions than the file it replaces.
    ///
    /// # Errors
    ///
    /// `InvalidInput` when `dest` has no file name or is a directory, or when the directory was
    /// swapped while staging (the temp file is removed); otherwise the failing OS error.
    pub fn create(dest: &Path) -> io::Result<(Self, File)> {
        let (dir_path, name) = parent_of(dest)?;
        let canon = fs::canonicalize(dir_path)?;
        let dir = durable::open_dir_file(&canon)?;
        let parent = durable::file_identity(&dir)?;
        let dest = canon.join(name);
        let (tmp, file) = create_temp(&canon, kept_mode(&dest)?)?;
        if let Err(e) = still_placed(&canon, parent, &tmp, &file) {
            let _ = fs::remove_file(&tmp);
            return Err(e);
        }
        Ok((Self { tmp, dest, file, parent, synced: None }, dir))
    }

    /// Writes all of `data` at `offset` of the temp file (it is unsynced again afterwards).
    ///
    /// # Errors
    ///
    /// The write's OS error.
    pub fn write_at(&mut self, offset: u64, data: &[u8]) -> io::Result<()> {
        self.synced = None;
        self.file.write_all_at(data, offset)
    }

    // @sace-calls end_of
    // @sace-calls write_at
    /// Appends all of `data` to the temp file.
    ///
    /// # Errors
    ///
    /// `EFBIG` (`ERR_LIMIT`) when the new end would not fit in a SAL `Int` (nothing is written),
    /// else the `fstat` or write error.
    pub fn append(&mut self, data: &[u8]) -> io::Result<()> {
        let end = self.file.metadata()?.len();
        durable::end_of(end, data.len()).map_err(|_| io::Error::from_raw_os_error(libc::EFBIG))?;
        self.write_at(end, data)
    }

    // @sace-calls sync_file
    /// Syncs the temp file with `strength`; the directory is later synced with the same strength.
    ///
    /// # Errors
    ///
    /// The sync's OS error (the write stays unsynced).
    pub fn sync(&mut self, strength: SyncStrength) -> io::Result<Achieved> {
        let achieved = durable::sync_file(&self.file, strength)?;
        self.synced = Some((strength, achieved));
        Ok(achieved)
    }

    // @sace-calls file_identity
    /// The last sync, when the temp file is synced and both `dir` and the destination's
    /// canonical directory (looked up by path again) are still the directory staged into.
    fn commit_check(&self, dir: &File) -> io::Result<(SyncStrength, Achieved)> {
        let sync = self.synced.ok_or_else(refused)?;
        let here = fs::metadata(self.dest.parent().ok_or_else(refused)?).map(|m| (m.dev(), m.ino()))?;
        if durable::file_identity(dir)? != self.parent || here != self.parent {
            return Err(refused());
        }
        Ok(sync)
    }

    // @sace-calls commit_check
    // @sace-calls abort
    // @sace-calls sync_dir_file
    /// Renames the synced temp file over the destination and syncs `dir`; returns the weaker of
    /// the file's and the directory's achieved durability.
    ///
    /// # Errors
    ///
    /// `InvalidInput` when unsynced or when `dir` is not the destination's directory (the temp
    /// file is removed), the rename error (temp removed), or the directory sync error.
    pub fn commit(self, dir: &File) -> io::Result<Achieved> {
        let (strength, file_achieved) = match self.commit_check(dir) {
            Ok(sync) => sync,
            Err(e) => {
                let _ = self.abort();
                return Err(e);
            }
        };
        let Self { tmp, dest, file, .. } = self;
        drop(file);
        if let Err(e) = fs::rename(&tmp, &dest) {
            let _ = fs::remove_file(&tmp);
            return Err(e);
        }
        Ok(file_achieved.min(durable::sync_dir_file(dir, strength)?))
    }

    /// Closes and removes the temp file (already gone is fine).
    ///
    /// # Errors
    ///
    /// The removal error other than `NotFound`.
    pub fn abort(self) -> io::Result<()> {
        drop(self.file);
        match fs::remove_file(&self.tmp) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            other => other,
        }
    }
}

// @sace-calls create
// @sace-calls write_at
// @sace-calls sync
// @sace-calls abort
// @sace-calls commit
/// Atomically and durably replaces (or creates) `dest` with `data`: stage, write, sync with
/// `strength`, rename, then sync the directory with `strength`. Readers see the old file or the
/// complete new one; a failure before the rename leaves neither a partial destination nor a temp
/// file, and a directory sync failure is returned, never ignored.
///
/// # Errors
///
/// See [`Staged::create`] and [`Staged::commit`].
pub fn write_atomic_durable(dest: &Path, data: &[u8], strength: SyncStrength) -> io::Result<Achieved> {
    let (mut staged, dir) = Staged::create(dest)?;
    if let Err(e) = staged.write_at(0, data).and_then(|()| staged.sync(strength)) {
        let _ = staged.abort();
        return Err(e);
    }
    staged.commit(&dir)
}

// @sace-calls create
// @sace-calls insert_fs
/// Stages a replacement of `dest` and returns its handle.
///
/// # Errors
///
/// The [`Staged::create`] status, or `ERR_LIMIT` on handle exhaustion (the temp is removed).
pub fn stage(dest: &Path) -> Result<i64, i32> {
    let (staged, _dir) = Staged::create(dest).map_err(|e| io_status(&e))?;
    let slot = Arc::new(Mutex::new(Some(staged)));
    fs_handles::insert_fs(FsHandle::Staged(Arc::clone(&slot))).inspect_err(|_| {
        if let Some(s) = slot.lock().unwrap_or_else(PoisonError::into_inner).take() {
            let _ = s.abort();
        }
    })
}

// @sace-calls staged_slot_of
/// Runs `f` on the live staged write `h` (`ERR_INVALID_HANDLE` for a handle of another kind).
fn with_staged<R>(h: i64, f: impl FnOnce(&mut Staged) -> io::Result<R>) -> Result<R, i32> {
    let slot = fs_handles::staged_slot_of(h)?;
    let mut guard = slot.lock().unwrap_or_else(PoisonError::into_inner);
    let staged = guard.as_mut().ok_or(ERR_INVALID_HANDLE)?;
    f(staged).map_err(|e| io_status(&e))
}

// @sace-calls remove_fs
/// Takes staged write `h` out of the table; it is dead from now on (a handle of another kind
/// is `ERR_INVALID_HANDLE` and stays live).
fn take_staged(h: i64) -> Result<Staged, i32> {
    let Some(FsHandle::Staged(slot)) = fs_handles::remove_fs(h, FsKind::Staged) else { return Err(ERR_INVALID_HANDLE) };
    slot.lock().unwrap_or_else(PoisonError::into_inner).take().ok_or(ERR_INVALID_HANDLE)
}

// @sace-calls non_negative
// @sace-calls end_of
// @sace-calls with_staged
/// Writes `data` at `offset` of staged write `h`.
///
/// # Errors
///
/// `ERR_INVALID_ARG` / `ERR_LIMIT` for a bad range, `ERR_INVALID_HANDLE`, or the OS status.
pub fn staged_write_at(h: i64, offset: i64, data: &[u8]) -> Result<(), i32> {
    let offset = durable::non_negative(offset)?;
    durable::end_of(offset, data.len())?;
    with_staged(h, |s| s.write_at(offset, data))
}

// @sace-calls with_staged
// @sace-calls append
/// Appends `data` to staged write `h`; the new end is checked with [`durable::end_of`] first.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, `ERR_LIMIT` when the end overflows a SAL `Int`, or the OS status.
pub fn staged_append(h: i64, data: &[u8]) -> Result<(), i32> {
    with_staged(h, |s| s.append(data))
}

// @sace-calls with_staged
/// Syncs staged write `h` with `strength`.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, or the sync's OS status.
pub fn staged_sync(h: i64, strength: SyncStrength) -> Result<Achieved, i32> {
    with_staged(h, |s| s.sync(strength))
}

// @sace-calls take_staged
// @sace-calls dir_of
/// Commits staged write `h` into directory `dir` (see [`Staged::commit`]); `h` is dead
/// afterwards whatever the outcome, and its temp file is gone unless the rename happened.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE` for a dead `h` or `dir`, else the [`Staged::commit`] status.
pub fn staged_commit(h: i64, dir: i64) -> Result<Achieved, i32> {
    let staged = take_staged(h)?;
    let dir = match durable::dir_of(dir) {
        Ok(d) => d,
        Err(code) => {
            let _ = staged.abort();
            return Err(code);
        }
    };
    staged.commit(&dir).map_err(|e| io_status(&e))
}

// @sace-calls take_staged
/// Aborts staged write `h`, removing its temp file.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE`, or the removal's OS status.
pub fn staged_abort(h: i64) -> Result<(), i32> {
    take_staged(h)?.abort().map_err(|e| io_status(&e))
}

// @sace-calls live_fs_count
/// The number of open staged writes (for zero-leak assertions).
#[must_use]
pub fn open_staged_count() -> i64 {
    fs_handles::live_fs_count(FsKind::Staged)
}
