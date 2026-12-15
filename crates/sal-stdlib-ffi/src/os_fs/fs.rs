//! `stdlib::fs` exports: whole-file reads, crash-safe atomic writes, metadata queries, directory
//! creation / removal, the temp directory and a deterministic directory walk.
//!
//! [`write_atomic`] never leaves a partial destination: it writes a fresh `O_CREAT | O_EXCL`
//! temp file `.sal_tmp_<pid>_<seq>` in the destination's own directory (same filesystem, so the
//! `rename` is atomic), `fsync`s it, renames it over the destination and then `fsync`s the
//! directory (best effort). Any failure before the rename removes the temp file.
//!
//! [`walk_sorted`] never follows a symbolic link (it lists the link itself), so link loops are
//! harmless; its result is sorted by relative UTF-8 path, independent of directory order.

use crate::ffi_helpers;
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_LIMIT, ERR_OK, HandleTable};
use crate::rt_bridge::{read_sal_bytes, read_sal_str};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// Per-process sequence number of atomic-write temp files.
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Open directory walks: the sorted relative paths of each.
static WALKS: HandleTable<Vec<String>> = HandleTable::new();

/// Temp-name attempts before an atomic write gives up (stale names from a crashed process).
const TMP_ATTEMPTS: u32 = 64;

/// Most entries one walk may list.
pub const MAX_WALK_ENTRIES: usize = 1 << 20;

/// Creates a fresh temp file in `dir` with `O_CREAT | O_EXCL` (never reuses an existing file).
fn create_temp(dir: &Path) -> io::Result<(PathBuf, File)> {
    let pid = std::process::id();
    let mut last = io::Error::from(io::ErrorKind::AlreadyExists);
    for _ in 0..TMP_ATTEMPTS {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!(".sal_tmp_{pid}_{seq}"));
        match OpenOptions::new().write(true).create_new(true).open(&tmp) {
            Ok(file) => return Ok((tmp, file)),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => last = e,
            Err(e) => return Err(e),
        }
    }
    Err(last)
}

/// Fills the temp file (keeping an existing destination's permissions), `fsync`s and closes it,
/// then renames it over `dest`.
fn fill_and_rename(mut file: File, tmp: &Path, dest: &Path, data: &[u8]) -> io::Result<()> {
    if let Ok(meta) = fs::metadata(dest)
        && meta.is_file()
    {
        file.set_permissions(meta.permissions())?;
    }
    file.write_all(data)?;
    file.sync_all()?;
    drop(file);
    fs::rename(tmp, dest)
}

// @sace-calls create_temp
// @sace-calls fill_and_rename
/// Atomically replaces (or creates) `dest` with `data`: readers see either the old file or the
/// complete new one, and a failure leaves neither a partial destination nor a temp file.
///
/// # Errors
///
/// `InvalidInput` when `dest` has no file name; otherwise the failing step's OS error.
pub fn write_atomic(dest: &Path, data: &[u8]) -> io::Result<()> {
    if dest.file_name().is_none() {
        return Err(io::Error::from(io::ErrorKind::InvalidInput));
    }
    let dir = match dest.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    let (tmp, file) = create_temp(dir)?;
    if let Err(e) = fill_and_rename(file, &tmp, dest, data) {
        let _ = fs::remove_file(&tmp);
        return Err(e);
    }
    if let Ok(d) = File::open(dir) {
        let _ = d.sync_all();
    }
    Ok(())
}

// @sace-calls io_status
/// Every entry under directory `root` down to `max_depth` levels (`1` = its direct children),
/// as `/`-joined paths relative to `root`, sorted bytewise. Symbolic links are listed but never
/// followed, and `root` itself must be a real directory (not a link).
///
/// # Errors
///
/// `ERR_NOT_FOUND` / `ERR_PERMISSION` / `ERR_IO` from the OS, `ERR_INVALID_ARG` when `root` is
/// not a directory or a name is not UTF-8, `ERR_LIMIT` past [`MAX_WALK_ENTRIES`] entries.
pub fn walk_sorted(root: &Path, max_depth: usize) -> Result<Vec<String>, i32> {
    let meta = fs::symlink_metadata(root).map_err(|e| ffi_helpers::io_status(&e))?;
    if !meta.is_dir() {
        return Err(ERR_INVALID_ARG);
    }
    let mut found = Vec::new();
    let mut pending = vec![(root.to_path_buf(), String::new(), 0_usize)];
    while let Some((dir, rel, depth)) = pending.pop() {
        if depth >= max_depth {
            continue;
        }
        for entry in fs::read_dir(&dir).map_err(|e| ffi_helpers::io_status(&e))? {
            let entry = entry.map_err(|e| ffi_helpers::io_status(&e))?;
            let name = entry.file_name().into_string().map_err(|_| ERR_INVALID_ARG)?;
            let child = if rel.is_empty() { name } else { format!("{rel}/{name}") };
            // `DirEntry::file_type` does not follow links: a linked directory is not descended.
            if entry.file_type().map_err(|e| ffi_helpers::io_status(&e))?.is_dir() {
                pending.push((entry.path(), child.clone(), depth + 1));
            }
            found.push(child);
            if found.len() > MAX_WALK_ENTRIES {
                return Err(ERR_LIMIT);
            }
        }
    }
    found.sort_unstable();
    Ok(found)
}

// @sace-calls sal_path
// @sace-calls io_status
// @sace-calls put_bytes
/// The bytes of file `path` through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_read_bytes(path: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Some(path)) = (out, ffi_helpers::sal_path(path)) else { return ERR_INVALID_ARG };
    match fs::read(path) {
        Ok(data) => ffi_helpers::put_bytes(out, &data),
        Err(e) => ffi_helpers::io_status(&e),
    }
}

// @sace-calls sal_path
// @sace-calls io_status
// @sace-calls put_str
/// The UTF-8 text of file `path` through `out` (`ERR_INVALID_ARG` if it is not UTF-8).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_read_text(path: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Some(path)) = (out, ffi_helpers::sal_path(path)) else { return ERR_INVALID_ARG };
    match fs::read(path).map(String::from_utf8) {
        Ok(Ok(text)) => ffi_helpers::put_str(out, &text),
        Ok(Err(_)) => ERR_INVALID_ARG,
        Err(e) => ffi_helpers::io_status(&e),
    }
}

// @sace-calls sal_path
// @sace-calls write_atomic
// @sace-calls io_status
/// Atomically replaces file `path` with the SAL `Bytes` `data` (see [`write_atomic`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_write_atomic(path: i64, data: i64) -> i32 {
    let (Some(path), Some(data)) = (ffi_helpers::sal_path(path), read_sal_bytes(data)) else { return ERR_INVALID_ARG };
    write_atomic(&path, &data).map_or_else(|e| ffi_helpers::io_status(&e), |()| ERR_OK)
}

// @sace-calls sal_path
// @sace-calls write_atomic
// @sace-calls io_status
/// Atomically replaces file `path` with the SAL `String` `text` (see [`write_atomic`]).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_write_text_atomic(path: i64, text: i64) -> i32 {
    let (Some(path), Some(text)) = (ffi_helpers::sal_path(path), read_sal_str(text)) else { return ERR_INVALID_ARG };
    write_atomic(&path, text.as_bytes()).map_or_else(|e| ffi_helpers::io_status(&e), |()| ERR_OK)
}

// @sace-calls sal_path
/// `1` if `path` exists (following links), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_exists(path: i64) -> i64 {
    i64::from(ffi_helpers::sal_path(path).is_some_and(|p| fs::metadata(p).is_ok()))
}

// @sace-calls sal_path
/// `1` if `path` is a regular file (following links), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_is_file(path: i64) -> i64 {
    i64::from(ffi_helpers::sal_path(path).is_some_and(|p| fs::metadata(p).is_ok_and(|m| m.is_file())))
}

// @sace-calls sal_path
/// `1` if `path` is a directory (following links), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_is_dir(path: i64) -> i64 {
    i64::from(ffi_helpers::sal_path(path).is_some_and(|p| fs::metadata(p).is_ok_and(|m| m.is_dir())))
}

// @sace-calls sal_path
// @sace-calls io_status
/// The byte size of regular file `path` through `out` (`ERR_INVALID_ARG` for a non-file).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_file_size(path: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Some(path)) = (out, ffi_helpers::sal_path(path)) else { return ERR_INVALID_ARG };
    match fs::metadata(path) {
        Ok(meta) if meta.is_file() => i64::try_from(meta.len()).map_or(ERR_LIMIT, |len| {
            *out = len;
            ERR_OK
        }),
        Ok(_) => ERR_INVALID_ARG,
        Err(e) => ffi_helpers::io_status(&e),
    }
}

// @sace-calls sal_path
// @sace-calls io_status
// @sace-calls status
/// Creates directory `path` and every missing parent (an existing directory is `ERR_OK`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_mkdir_all(path: i64) -> i32 {
    let Some(path) = ffi_helpers::sal_path(path) else { return ERR_INVALID_ARG };
    ffi_helpers::status(fs::create_dir_all(path).map_err(|e| ffi_helpers::io_status(&e)))
}

// @sace-calls sal_path
// @sace-calls io_status
// @sace-calls status
/// Removes file (or symbolic link) `path`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_remove_file(path: i64) -> i32 {
    let Some(path) = ffi_helpers::sal_path(path) else { return ERR_INVALID_ARG };
    ffi_helpers::status(fs::remove_file(path).map_err(|e| ffi_helpers::io_status(&e)))
}

// @sace-calls sal_path
// @sace-calls io_status
// @sace-calls status
/// Removes directory `path` with all its contents, never following links (a link is removed,
/// not its target). A filesystem root is refused with `ERR_INVALID_ARG`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_remove_dir_all(path: i64) -> i32 {
    let Some(path) = ffi_helpers::sal_path(path).filter(|p| p.parent().is_some()) else { return ERR_INVALID_ARG };
    ffi_helpers::status(fs::remove_dir_all(path).map_err(|e| ffi_helpers::io_status(&e)))
}

// @sace-calls put_str
/// The system temp directory through `out` (`ERR_INVALID_ARG` if it is not UTF-8).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_temp_dir(out: Option<&mut i64>) -> i32 {
    let Some(out) = out else { return ERR_INVALID_ARG };
    std::env::temp_dir().to_str().map_or(ERR_INVALID_ARG, |dir| ffi_helpers::put_str(out, dir))
}

// @sace-calls sal_path
// @sace-calls walk_sorted
// @sace-calls insert
/// Walks `root` (see [`walk_sorted`]) and stores the listing under a fresh handle in `out`;
/// close it with [`sal_std_fs_walk_close`].
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_walk_open(root: i64, max_depth: i64, out: Option<&mut i64>) -> i32 {
    let (Some(out), Some(root), Ok(depth)) = (out, ffi_helpers::sal_path(root), usize::try_from(max_depth)) else { return ERR_INVALID_ARG };
    match walk_sorted(&root, depth) {
        Ok(found) => match WALKS.insert(found) {
            0 => ERR_LIMIT,
            handle => {
                *out = handle;
                ERR_OK
            }
        },
        Err(code) => code,
    }
}

// @sace-calls with
/// The number of entries of walk `h`; `-1` for an unknown or closed handle.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_walk_len(h: i64) -> i64 {
    WALKS.with(h, |found| i64::try_from(found.len()).unwrap_or(i64::MAX)).unwrap_or(-1)
}

// @sace-calls with
// @sace-calls put_str
/// Entry `idx` of walk `h` through `out` (`ERR_INVALID_HANDLE` / `ERR_INVALID_ARG`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_walk_get(h: i64, idx: i64, out: Option<&mut i64>) -> i32 {
    let Some(out) = out else { return ERR_INVALID_ARG };
    // Copy the entry out first: the table lock is not held while the runtime allocates.
    let entry = WALKS.with(h, |found| usize::try_from(idx).ok().and_then(|i| found.get(i).cloned()));
    match entry {
        Some(Some(path)) => ffi_helpers::put_str(out, &path),
        Some(None) => ERR_INVALID_ARG,
        None => ERR_INVALID_HANDLE,
    }
}

// @sace-calls remove
/// Closes walk `h`; a stale or double close is `ERR_INVALID_HANDLE`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_walk_close(h: i64) -> i32 {
    WALKS.remove(h).map_or(ERR_INVALID_HANDLE, |_| ERR_OK)
}

// @sace-calls len
/// The number of open walk handles (for leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_fs_open_walk_count() -> i64 {
    i64::try_from(WALKS.len()).unwrap_or(i64::MAX)
}
