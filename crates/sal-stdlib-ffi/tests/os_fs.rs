//! SAL 1.1.5 Wave 2B: the `stdlib::os` / `stdlib::fs` C ABI. Covered here: atomic writes (overwrite,
//! kept permissions, and no temp file left after any failure), error mapping, metadata,
//! directory creation and removal, the deterministic walk that never follows links, `flock`
//! contention and release, the signal-safe shutdown flag, and stdin line splitting. The
//! `os_fs/cli.rs` half drives the real `sal` binary: a leaked `FileLock` is a compile error,
//! `exit` sets the process status, and `stdinReadLine` reads a pipe.

mod common;

#[path = "os_fs/cli.rs"]
mod cli;

#[path = "os_fs/durable.rs"]
mod durable;

#[path = "os_fs/durable_audit.rs"]
mod durable_audit;

#[path = "os_fs/sys.rs"]
mod sys;

use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_NOT_FOUND, ERR_OK};
use sal_stdlib_ffi::os_fs::fs::{
    sal_std_fs_exists, sal_std_fs_file_size, sal_std_fs_is_dir, sal_std_fs_is_file, sal_std_fs_mkdir_all, sal_std_fs_open_walk_count,
    sal_std_fs_read_bytes, sal_std_fs_read_text, sal_std_fs_remove_dir_all, sal_std_fs_remove_file, sal_std_fs_temp_dir,
    sal_std_fs_walk_close, sal_std_fs_walk_get, sal_std_fs_walk_len, sal_std_fs_walk_open, sal_std_fs_write_atomic,
    sal_std_fs_write_text_atomic, walk_sorted, write_atomic,
};
use sal_stdlib_ffi::rt_bridge::{read_sal_bytes, read_sal_str};
use sal_stdlib_ffi::stdlib_jit_symbols;
use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::{Path, PathBuf};

// @sace-calls sal_str
/// A fresh SAL runtime `String` handle holding `text` (the real `sal-native` runtime).
pub(crate) fn sal_str(text: &str) -> i64 {
    common::sal_str(text)
}

// @sace-calls sal_bytes
/// A fresh SAL runtime `Bytes` handle holding `data`.
pub(crate) fn sal_bytes(data: &[u8]) -> i64 {
    common::sal_bytes(data)
}

/// A runtime `String` handle for `path`.
pub(crate) fn sal_p(path: &Path) -> i64 {
    sal_str(path.to_str().expect("UTF-8 temp path"))
}

// @sace-calls call_ok
/// Runs an export with an `out` slot: `Ok(out)` on `ERR_OK`, else the status.
pub(crate) fn with_out(f: impl FnOnce(Option<&mut i64>) -> i32) -> Result<i64, i32> {
    common::call_ok(f)
}

/// Names in `dir` that look like atomic-write temp files.
fn temp_leftovers(dir: &Path) -> Vec<String> {
    fs::read_dir(dir)
        .map(|rd| rd.filter_map(Result::ok).map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.starts_with(".sal_tmp_")).collect())
        .unwrap_or_default()
}

// @sace-calls stdlib_jit_symbols
#[test]
fn every_os_fs_export_is_registered_once() {
    let names: Vec<&str> = stdlib_jit_symbols().iter().map(|(name, _)| *name).collect();
    let unique: BTreeSet<&str> = names.iter().copied().collect();
    assert_eq!(unique.len(), names.len(), "duplicate JIT symbol: {names:?}");
    assert!(stdlib_jit_symbols().iter().all(|(_, addr)| !addr.is_null()));
    let ours: Vec<&str> = names.iter().copied().filter(|n| n.starts_with("sal_std_os_") || n.starts_with("sal_std_fs_")).collect();
    assert_eq!(ours.len(), 56, "{ours:?}");
    for want in ["sal_std_fs_write_atomic", "sal_std_fs_lock", "sal_std_fs_walk_open", "sal_std_os_install_shutdown_handler", "sal_std_fs_staged_commit", "sal_std_fs_dir_sync"] {
        assert!(ours.contains(&want), "{want} missing: {ours:?}");
    }
}

// @sace-calls write_atomic
// @sace-calls sal_std_fs_write_atomic
// @sace-calls sal_std_fs_write_text_atomic
// @sace-calls sal_std_fs_read_text
// @sace-calls read_sal_str
#[test]
fn atomic_write_creates_overwrites_and_keeps_permissions() {
    let tmp = common::TempDir::new("atomic");
    let dest = tmp.0.join("state.json");
    write_atomic(&dest, b"{\"v\":1}").expect("create");
    assert_eq!(fs::read(&dest).ok().as_deref(), Some(&b"{\"v\":1}"[..]));
    fs::set_permissions(&dest, fs::Permissions::from_mode(0o600)).expect("chmod");
    assert_eq!(sal_std_fs_write_atomic(sal_p(&dest), sal_bytes(b"\x00\xFFraw")), ERR_OK);
    assert_eq!(fs::read(&dest).ok().as_deref(), Some(&b"\x00\xFFraw"[..]));
    let mode = fs::metadata(&dest).map_or(0, |m| m.permissions().mode() & 0o777);
    assert_eq!(mode, 0o600, "an overwrite keeps the destination's permissions");
    assert_eq!(sal_std_fs_write_text_atomic(sal_p(&dest), sal_str("héllo\n")), ERR_OK);
    let text = with_out(|out| sal_std_fs_read_text(sal_p(&dest), out)).ok().and_then(read_sal_str);
    assert_eq!(text.as_deref(), Some("héllo\n"));
    assert_eq!(sal_std_fs_write_text_atomic(sal_p(&dest), sal_str("")), ERR_OK);
    assert_eq!(fs::metadata(&dest).map(|m| m.len()).ok(), Some(0), "an empty write truncates atomically");
    assert!(temp_leftovers(&tmp.0).is_empty(), "{:?}", temp_leftovers(&tmp.0));
    for i in 0..50_u8 {
        write_atomic(&dest, &[i; 64]).expect("rewrite");
    }
    assert_eq!(fs::read(&dest).ok(), Some(vec![49; 64]));
    assert!(temp_leftovers(&tmp.0).is_empty());
}

// @sace-calls write_atomic
// @sace-calls sal_std_fs_write_atomic
#[test]
fn failed_atomic_writes_leave_no_partial_or_temp_file() {
    let tmp = common::TempDir::new("atomic_fail");
    let missing = tmp.0.join("no").join("such").join("dir").join("f.bin");
    assert_eq!(sal_std_fs_write_atomic(sal_p(&missing), sal_bytes(b"data")), ERR_NOT_FOUND);
    assert!(!missing.exists());
    assert!(temp_leftovers(&tmp.0).is_empty());
    // A destination that is a directory: the temp file is written, the rename fails, and the
    // temp file is removed again.
    let dir_dest = tmp.0.join("occupied");
    fs::create_dir_all(dir_dest.join("inner")).expect("mkdir");
    assert!(write_atomic(&dir_dest, b"payload").is_err());
    assert!(dir_dest.join("inner").is_dir(), "the directory is untouched");
    assert!(temp_leftovers(&tmp.0).is_empty(), "{:?}", temp_leftovers(&tmp.0));
    assert!(write_atomic(Path::new("/"), b"x").is_err(), "no file name");
    assert_eq!(sal_std_fs_write_atomic(sal_str(""), sal_bytes(b"x")), ERR_INVALID_ARG);
    assert_eq!(sal_std_fs_write_atomic(sal_str("bad\0name"), sal_bytes(b"x")), ERR_INVALID_ARG);
    assert_eq!(sal_std_fs_write_atomic(-5, sal_bytes(b"x")), ERR_INVALID_ARG, "invalid path handle");
    assert_eq!(sal_std_fs_write_atomic(sal_p(&tmp.0.join("f")), -5), ERR_INVALID_ARG, "invalid data handle");
    assert!(!tmp.0.join("f").exists());
}

// @sace-calls sal_std_fs_read_bytes
// @sace-calls sal_std_fs_read_text
// @sace-calls read_sal_bytes
#[test]
fn reads_map_errors_to_stable_codes() {
    let tmp = common::TempDir::new("read");
    let bin = tmp.0.join("bin");
    fs::write(&bin, [0xC3_u8, 0x28, 0x00]).expect("write");
    let bytes = with_out(|out| sal_std_fs_read_bytes(sal_p(&bin), out)).ok().and_then(read_sal_bytes);
    assert_eq!(bytes, Some(vec![0xC3, 0x28, 0x00]));
    assert_eq!(with_out(|out| sal_std_fs_read_text(sal_p(&bin), out)), Err(ERR_INVALID_ARG), "invalid UTF-8");
    let missing = tmp.0.join("missing");
    assert_eq!(with_out(|out| sal_std_fs_read_bytes(sal_p(&missing), out)), Err(ERR_NOT_FOUND));
    assert_eq!(with_out(|out| sal_std_fs_read_text(sal_p(&bin.join("x")), out)), Err(ERR_NOT_FOUND), "ENOTDIR");
    assert_eq!(with_out(|out| sal_std_fs_read_bytes(sal_p(&tmp.0), out)), Err(ERR_INVALID_ARG), "EISDIR");
    assert_eq!(sal_std_fs_read_bytes(sal_p(&bin), None), ERR_INVALID_ARG, "null out");
    let empty = tmp.0.join("empty");
    fs::write(&empty, b"").expect("write");
    let text = with_out(|out| sal_std_fs_read_text(sal_p(&empty), out)).ok().and_then(read_sal_str);
    assert_eq!(text.as_deref(), Some(""));
}

// @sace-calls sal_std_fs_exists
// @sace-calls sal_std_fs_is_file
// @sace-calls sal_std_fs_is_dir
// @sace-calls sal_std_fs_file_size
// @sace-calls sal_std_fs_mkdir_all
// @sace-calls sal_std_fs_remove_file
// @sace-calls sal_std_fs_remove_dir_all
// @sace-calls sal_std_fs_temp_dir
#[test]
fn metadata_mkdir_and_removal() {
    let tmp = common::TempDir::new("meta");
    let deep = tmp.0.join("a").join("b").join("c");
    assert_eq!(sal_std_fs_mkdir_all(sal_p(&deep)), ERR_OK);
    assert_eq!(sal_std_fs_mkdir_all(sal_p(&deep)), ERR_OK, "an existing directory is fine");
    let file = deep.join("f.txt");
    fs::write(&file, b"12345").expect("write");
    assert_eq!((sal_std_fs_exists(sal_p(&file)), sal_std_fs_is_file(sal_p(&file)), sal_std_fs_is_dir(sal_p(&file))), (1, 1, 0));
    assert_eq!((sal_std_fs_exists(sal_p(&deep)), sal_std_fs_is_file(sal_p(&deep)), sal_std_fs_is_dir(sal_p(&deep))), (1, 0, 1));
    assert_eq!(with_out(|out| sal_std_fs_file_size(sal_p(&file), out)), Ok(5));
    assert_eq!(with_out(|out| sal_std_fs_file_size(sal_p(&deep), out)), Err(ERR_INVALID_ARG));
    assert_eq!(sal_std_fs_mkdir_all(sal_p(&file.join("sub"))), ERR_NOT_FOUND, "a file in the way");
    for bad in [-1, 0, sal_str("")] {
        assert_eq!((sal_std_fs_exists(bad), sal_std_fs_is_file(bad), sal_std_fs_is_dir(bad)), (0, 0, 0));
    }
    // `removeDirAll` deletes a link, never what it points at.
    let keep = tmp.0.join("keep");
    fs::create_dir_all(&keep).expect("mkdir keep");
    fs::write(keep.join("precious"), b"!").expect("write");
    symlink(&keep, deep.join("link")).expect("symlink");
    assert_eq!(sal_std_fs_remove_file(sal_p(&file)), ERR_OK);
    assert_eq!(sal_std_fs_remove_file(sal_p(&file)), ERR_NOT_FOUND);
    assert_eq!(sal_std_fs_remove_dir_all(sal_p(&tmp.0.join("a"))), ERR_OK);
    assert_eq!(sal_std_fs_exists(sal_p(&tmp.0.join("a"))), 0);
    assert!(keep.join("precious").is_file(), "the link target survives");
    assert_eq!(sal_std_fs_remove_dir_all(sal_str("/")), ERR_INVALID_ARG, "a root is refused");
    assert_eq!(sal_std_fs_remove_dir_all(sal_p(&tmp.0.join("gone"))), ERR_NOT_FOUND);
    let tmpdir = with_out(|out| sal_std_fs_temp_dir(out)).ok().and_then(read_sal_str);
    assert_eq!(tmpdir.map(PathBuf::from), Some(std::env::temp_dir()));
}

// @sace-calls walk_sorted
// @sace-calls sal_std_fs_walk_open
// @sace-calls sal_std_fs_walk_len
// @sace-calls sal_std_fs_walk_get
// @sace-calls sal_std_fs_walk_close
// @sace-calls sal_std_fs_open_walk_count
#[test]
fn walk_is_sorted_depth_bounded_and_never_follows_links() {
    let tmp = common::TempDir::new("walk");
    let root = tmp.0.join("root");
    for dir in ["b/z", "a", "a.d", "c/d/e"] {
        fs::create_dir_all(root.join(dir)).expect("mkdir");
    }
    for file in ["b/z/2.txt", "b/1.txt", "a/x", "a.txt", "c/d/e/deep"] {
        fs::write(root.join(file), file).expect("write");
    }
    symlink(&root, root.join("b").join("loop")).expect("loop link");
    symlink(tmp.0.join("nowhere"), root.join("dangling")).expect("dangling link");
    let all = walk_sorted(&root, 64).expect("walk");
    let want = ["a", "a.d", "a.txt", "a/x", "b", "b/1.txt", "b/loop", "b/z", "b/z/2.txt", "c", "c/d", "c/d/e", "c/d/e/deep", "dangling"];
    assert_eq!(all, want, "bytewise order, links listed once and never descended");
    assert_eq!(walk_sorted(&root, 1).expect("depth 1"), ["a", "a.d", "a.txt", "b", "c", "dangling"]);
    assert_eq!(walk_sorted(&root, 0).expect("depth 0"), Vec::<String>::new());
    assert_eq!(walk_sorted(&root, 64).expect("again"), all, "deterministic");
    assert_eq!(walk_sorted(&root.join("a.txt"), 4), Err(ERR_INVALID_ARG), "a file is not a walk root");
    assert_eq!(walk_sorted(&root.join("b").join("loop"), 4), Err(ERR_INVALID_ARG), "a linked root is not followed");
    assert_eq!(walk_sorted(&tmp.0.join("missing"), 4), Err(ERR_NOT_FOUND));
    let before = sal_std_fs_open_walk_count();
    let h = with_out(|out| sal_std_fs_walk_open(sal_p(&root), 2, out)).expect("walk_open");
    assert_eq!(sal_std_fs_walk_len(h), 11);
    let first = with_out(|out| sal_std_fs_walk_get(h, 0, out)).ok().and_then(read_sal_str);
    let last = with_out(|out| sal_std_fs_walk_get(h, 10, out)).ok().and_then(read_sal_str);
    assert_eq!((first.as_deref(), last.as_deref()), (Some("a"), Some("dangling")));
    assert_eq!(with_out(|out| sal_std_fs_walk_get(h, 11, out)), Err(ERR_INVALID_ARG));
    assert_eq!(with_out(|out| sal_std_fs_walk_get(h, -1, out)), Err(ERR_INVALID_ARG));
    assert!(sal_std_fs_open_walk_count() > before);
    assert_eq!(sal_std_fs_walk_close(h), ERR_OK);
    assert_eq!(sal_std_fs_walk_close(h), ERR_INVALID_HANDLE, "double close");
    assert_eq!(sal_std_fs_walk_len(h), -1);
    assert_eq!(with_out(|out| sal_std_fs_walk_get(h, 0, out)), Err(ERR_INVALID_HANDLE));
    assert_eq!(with_out(|out| sal_std_fs_walk_open(sal_p(&root), -1, out)), Err(ERR_INVALID_ARG));
    assert_eq!(with_out(|out| sal_std_fs_walk_open(sal_p(&tmp.0.join("missing")), 1, out)), Err(ERR_NOT_FOUND));
}
