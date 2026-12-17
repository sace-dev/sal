//! Pre-bootstrap Wave 2A: durable `stdlib::fs`. Sync strengths never overstate durability,
//! positioned I/O is exact and fails closed past EOF, concurrent appends never interleave,
//! directory sync errors propagate (fault-injected and real), and staged writes refuse
//! unsynced or misplaced commits while always cleaning up their temp file.

use super::common::TempDir;
use super::{sal_bytes, sal_p, sal_str, with_out};
use sal_stdlib_ffi::handles::{ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_LIMIT, ERR_NOT_FOUND};
use sal_stdlib_ffi::os_fs::durable::{self, Achieved, SyncStrength, achieved_for};
use sal_stdlib_ffi::os_fs::durable_ffi::{
    sal_std_fs_dir_open, sal_std_fs_dir_sync_path, sal_std_fs_file_open, sal_std_fs_file_read_exact_at, sal_std_fs_stage,
    sal_std_fs_write_atomic_durable,
};
use sal_stdlib_ffi::os_fs::fs::write_atomic;
use sal_stdlib_ffi::os_fs::staged;
use sal_stdlib_ffi::rt_bridge::read_sal_bytes;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::sync::Arc;
use std::thread;

/// Entries of `dir` (names), sorted.
fn names(dir: &Path) -> Vec<String> {
    let mut all: Vec<String> = fs::read_dir(dir).map(|rd| rd.filter_map(Result::ok).map(|e| e.file_name().to_string_lossy().into_owned()).collect()).unwrap_or_default();
    all.sort();
    all
}

// @sace-calls achieved_for
// @sace-calls from_code
#[test]
fn achieved_durability_is_never_overstated() {
    use SyncStrength::{Ordered, PowerLoss};
    assert_eq!(achieved_for(PowerLoss, true, false), Achieved::PowerLoss, "Linux fsync");
    assert_eq!(achieved_for(PowerLoss, true, true), Achieved::PowerLoss, "Apple F_FULLFSYNC");
    assert_eq!(achieved_for(PowerLoss, false, false), Achieved::Degraded, "uncertified target");
    assert_eq!(achieved_for(Ordered, true, false), Achieved::Ordered, "Linux fdatasync");
    assert_eq!(achieved_for(Ordered, true, true), Achieved::PowerLoss, "Apple sync_data is F_FULLFSYNC");
    assert_eq!(achieved_for(Ordered, false, false), Achieved::Ordered);
    assert!(Achieved::Degraded < Achieved::Ordered && Achieved::Ordered < Achieved::PowerLoss);
    assert_eq!([Achieved::Ordered.code(), Achieved::PowerLoss.code(), Achieved::Degraded.code()], [0, 1, 2]);
    assert_eq!((SyncStrength::from_code(0), SyncStrength::from_code(1), SyncStrength::from_code(2)), (Some(Ordered), Some(PowerLoss), None));
    let certified = cfg!(any(target_os = "linux", target_os = "android", target_vendor = "apple"));
    assert_eq!(durable::POWER_LOSS_CERTIFIED, certified);
}

// @sace-calls open_file
// @sace-calls write_all_at
// @sace-calls read_exact_at
// @sace-calls file_len
// @sace-calls close_file
#[test]
fn positioned_io_is_exact_and_fails_closed() {
    let tmp = TempDir::new("dur_pos");
    let path = tmp.0.join("wal");
    assert_eq!(durable::open_file(&path, false), Err(ERR_NOT_FOUND));
    let h = durable::open_file(&path, true).expect("create");
    durable::write_all_at(h, 0, b"0123456789").expect("write");
    durable::write_all_at(h, 3, b"abc").expect("overlap");
    durable::write_all_at(h, 8, b"XYZW").expect("overlap the end");
    assert_eq!(durable::read_exact_at(h, 0, 12), Ok(b"012abc67XYZW".to_vec()));
    assert_eq!(durable::read_exact_at(h, 12, 0), Ok(Vec::new()));
    assert_eq!(durable::read_exact_at(h, 10, 3), Err(ERR_EOF), "short read past the end");
    assert_eq!(durable::read_exact_at(h, 13, 0), Err(ERR_EOF));
    assert_eq!(durable::read_exact_at(h, -1, 1), Err(ERR_INVALID_ARG));
    assert_eq!(durable::read_exact_at(h, 0, -1), Err(ERR_INVALID_ARG));
    assert_eq!(durable::read_exact_at(h, 0, (1 << 30) + 1), Err(ERR_LIMIT));
    assert_eq!(durable::read_exact_at(h, i64::MAX, 1), Err(ERR_LIMIT), "offset + len overflows");
    assert_eq!(durable::write_all_at(h, i64::MAX, b"x"), Err(ERR_LIMIT));
    assert_eq!(durable::write_all_at(h, -4, b"x"), Err(ERR_INVALID_ARG));
    durable::write_all_at(h, 20, b"!").expect("past the end leaves a hole");
    assert_eq!(durable::file_len(h), Ok(21));
    assert_eq!(durable::read_exact_at(h, 12, 9), Ok(b"\0\0\0\0\0\0\0\0!".to_vec()));
    assert_eq!(fs::read(&path).ok().map(|d| d.len()), Some(21));
    durable::truncate(h, 4).expect("shrink");
    assert_eq!(durable::read_exact_at(h, 0, 5), Err(ERR_EOF));
    assert_eq!(durable::truncate(h, -1), Err(ERR_INVALID_ARG));
    let want = if durable::POWER_LOSS_CERTIFIED { Achieved::PowerLoss } else { Achieved::Degraded };
    assert_eq!(durable::sync_handle(h, SyncStrength::PowerLoss), Ok(want));
    assert!(durable::sync_handle(h, SyncStrength::Ordered).is_ok());
    assert_eq!(durable::close_file(h), Ok(()));
    assert_eq!(durable::close_file(h), Err(ERR_INVALID_HANDLE), "double close");
    assert_eq!(durable::read_exact_at(h, 0, 1), Err(ERR_INVALID_HANDLE));
    assert_eq!(durable::open_file(&tmp.0, true), Err(ERR_INVALID_ARG), "a directory is not a file");
    assert_eq!(fs::read(&path).ok(), Some(b"012a".to_vec()));
}

// @sace-calls open_file
// @sace-calls append_all
// @sace-calls read_exact_at
#[test]
fn concurrent_appends_never_interleave() {
    let tmp = TempDir::new("dur_append");
    let h = durable::open_file(&tmp.0.join("log"), true).expect("create");
    let workers: Vec<_> = (0..8_u8)
        .map(|w| {
            thread::spawn(move || (0..50_u8).map(|i| durable::append_all(h, &[w, i, w, i, w, i, w, i]).expect("append")).collect::<Vec<i64>>())
        })
        .collect();
    let mut offsets: Vec<i64> = workers.into_iter().flat_map(|t| t.join().expect("worker")).collect();
    offsets.sort_unstable();
    assert_eq!(offsets, (0..400).map(|i| i * 8).collect::<Vec<i64>>(), "every append got its own 8-byte slot");
    let all = durable::read_exact_at(h, 0, 3200).expect("read back");
    assert!(all.chunks(8).all(|r| r[0] == r[2] && r[1] == r[3] && r[..4] == r[4..]), "a torn record");
    assert_eq!(durable::close_file(h), Ok(()));
}

// @sace-calls sal_std_fs_file_open
// @sace-calls sal_std_fs_file_read_exact_at
// @sace-calls sal_std_fs_dir_open
// @sace-calls sal_std_fs_dir_sync_path
// @sace-calls sal_std_fs_stage
// @sace-calls sal_std_fs_write_atomic_durable
#[test]
fn exports_check_out_slots_and_codes_first() {
    let tmp = TempDir::new("dur_ffi");
    let path = tmp.0.join("f");
    assert_eq!(sal_std_fs_file_open(sal_p(&path), 1, None), ERR_INVALID_ARG);
    assert!(!path.exists(), "a null out slot opens nothing");
    assert_eq!(sal_std_fs_stage(sal_p(&path), None), ERR_INVALID_ARG);
    assert_eq!(sal_std_fs_dir_open(sal_p(&tmp.0), None), ERR_INVALID_ARG);
    assert!(names(&tmp.0).is_empty(), "{:?}", names(&tmp.0));
    let h = with_out(|out| sal_std_fs_file_open(sal_p(&path), 1, out)).expect("open");
    durable::write_all_at(h, 0, b"abc").expect("write");
    let back = with_out(|out| sal_std_fs_file_read_exact_at(h, 1, 2, out)).ok().and_then(read_sal_bytes);
    assert_eq!(back.as_deref(), Some(&b"bc"[..]));
    assert_eq!(with_out(|out| sal_std_fs_file_read_exact_at(h, 2, 2, out)), Err(ERR_EOF));
    assert_eq!(durable::close_file(h), Ok(()));
    assert_eq!(with_out(|out| sal_std_fs_dir_sync_path(sal_p(&tmp.0), 7, out)), Err(ERR_INVALID_ARG), "bad strength");
    assert_eq!(with_out(|out| sal_std_fs_write_atomic_durable(sal_p(&path), sal_bytes(b"x"), -1, out)), Err(ERR_INVALID_ARG));
    assert_eq!(with_out(|out| sal_std_fs_write_atomic_durable(sal_str(""), sal_bytes(b"x"), 0, out)), Err(ERR_INVALID_ARG));
    assert_eq!(with_out(|out| sal_std_fs_write_atomic_durable(sal_p(&path), -9, 0, out)), Err(ERR_INVALID_ARG));
    let code = with_out(|out| sal_std_fs_write_atomic_durable(sal_p(&path), sal_bytes(b"new"), 1, out));
    assert_eq!(code, Ok(if durable::POWER_LOSS_CERTIFIED { 1 } else { 2 }));
    assert_eq!(fs::read(&path).ok(), Some(b"new".to_vec()));
}

// @sace-calls sync_dir_path
// @sace-calls open_dir
// @sace-calls sync_dir
// @sace-calls close_dir
// @sace-calls fail_next_dir_sync_for_test
// @sace-calls dir_sync_fault_guard
// @sace-calls write_atomic
#[test]
fn directory_sync_errors_propagate() {
    let _faults = durable::dir_sync_fault_guard();
    let tmp = TempDir::new("dur_dir");
    let file = tmp.0.join("f");
    fs::write(&file, b"x").expect("write");
    assert!(durable::sync_dir_path(&tmp.0, SyncStrength::PowerLoss).is_ok());
    assert_eq!(durable::sync_dir_path(&tmp.0.join("missing"), SyncStrength::Ordered), Err(ERR_NOT_FOUND));
    assert_eq!(durable::sync_dir_path(&file, SyncStrength::Ordered), Err(ERR_INVALID_ARG));
    assert_eq!(durable::open_dir(&file), Err(ERR_INVALID_ARG));
    let d = durable::open_dir(&tmp.0).expect("open dir");
    durable::fail_next_dir_sync_for_test();
    assert_eq!(durable::sync_dir(d, SyncStrength::PowerLoss), Err(ERR_IO), "injected EIO");
    assert!(durable::sync_dir(d, SyncStrength::PowerLoss).is_ok(), "one injected failure only");
    assert_eq!(durable::close_dir(d), Ok(()));
    assert_eq!(durable::sync_dir(d, SyncStrength::Ordered), Err(ERR_INVALID_HANDLE));
    // `write_atomic` no longer swallows a directory sync failure: the rename happened, the error
    // is still reported.
    durable::fail_next_dir_sync_for_test();
    let err = write_atomic(&file, b"renamed").expect_err("dir sync failure propagates");
    assert_eq!(err.raw_os_error(), Some(libc::EIO));
    assert_eq!(fs::read(&file).ok(), Some(b"renamed".to_vec()));
    // An unreadable (write + search only) directory fails before anything is written.
    let locked = tmp.0.join("locked");
    fs::create_dir(&locked).expect("mkdir");
    fs::write(locked.join("state"), b"old").expect("write");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o300)).expect("chmod");
    let enforced = fs::read_dir(&locked).is_err();
    let res = write_atomic(&locked.join("state"), b"new");
    fs::set_permissions(&locked, fs::Permissions::from_mode(0o700)).expect("chmod back");
    if enforced {
        assert_eq!(res.map_err(|e| e.kind()), Err(std::io::ErrorKind::PermissionDenied));
        assert_eq!(fs::read(locked.join("state")).ok(), Some(b"old".to_vec()));
        assert_eq!(names(&locked), ["state"], "no temp file");
    } else {
        eprintln!("directory permissions are not enforced here (root?); skipped the unreadable-dir case");
    }
}

// @sace-calls stage
// @sace-calls staged_append
// @sace-calls staged_write_at
// @sace-calls staged_sync
// @sace-calls staged_commit
// @sace-calls staged_abort
#[test]
fn staged_commits_are_synced_placed_and_clean() {
    let tmp = TempDir::new("dur_staged");
    let dest = tmp.0.join("db");
    fs::write(&dest, b"old").expect("write");
    fs::set_permissions(&dest, fs::Permissions::from_mode(0o640)).expect("chmod");
    let other = tmp.0.join("other");
    fs::create_dir(&other).expect("mkdir");
    let d = durable::open_dir(&tmp.0).expect("dir");
    let od = durable::open_dir(&other).expect("other dir");
    // Unsynced: refused and cleaned up.
    let s = staged::stage(&dest).expect("stage");
    staged::staged_append(s, b"new").expect("append");
    assert_eq!(staged::staged_commit(s, d), Err(ERR_INVALID_ARG));
    assert_eq!(staged::staged_abort(s), Err(ERR_INVALID_HANDLE), "commit consumed the handle");
    // Written to after its sync: unsynced again.
    let s = staged::stage(&dest).expect("stage");
    staged::staged_append(s, b"new").expect("append");
    staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
    staged::staged_write_at(s, 0, b"N").expect("write");
    assert_eq!(staged::staged_commit(s, d), Err(ERR_INVALID_ARG));
    // The wrong directory, or a dead one.
    let s = staged::stage(&dest).expect("stage");
    staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
    assert_eq!(staged::staged_commit(s, od), Err(ERR_INVALID_ARG));
    let s = staged::stage(&dest).expect("stage");
    staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
    assert_eq!(staged::staged_commit(s, -5), Err(ERR_INVALID_HANDLE));
    assert_eq!(fs::read(&dest).ok(), Some(b"old".to_vec()));
    assert_eq!(names(&tmp.0), ["db", "other"], "every refused commit removed its temp file");
    // The happy path keeps the destination's permissions.
    let s = staged::stage(&dest).expect("stage");
    staged::staged_append(s, b"hello").expect("append");
    staged::staged_write_at(s, 0, b"J").expect("patch");
    assert_eq!(staged::staged_write_at(s, -1, b"x"), Err(ERR_INVALID_ARG));
    assert_eq!(fs::read(&dest).ok(), Some(b"old".to_vec()), "invisible until committed");
    let want = if durable::POWER_LOSS_CERTIFIED { Achieved::PowerLoss } else { Achieved::Degraded };
    assert_eq!(staged::staged_sync(s, SyncStrength::PowerLoss), Ok(want));
    assert_eq!(staged::staged_commit(s, d), Ok(want));
    assert_eq!(fs::read(&dest).ok(), Some(b"Jello".to_vec()));
    assert_eq!(fs::metadata(&dest).map(|m| m.permissions().mode() & 0o777).ok(), Some(0o640));
    assert_eq!(names(&tmp.0), ["db", "other"]);
    // Abort removes the temp file; a second abort is a stale handle.
    let s = staged::stage(&tmp.0.join("fresh")).expect("stage");
    assert_eq!(names(&tmp.0).len(), 3);
    assert_eq!(staged::staged_abort(s), Ok(()));
    assert_eq!(staged::staged_abort(s), Err(ERR_INVALID_HANDLE));
    assert_eq!(staged::staged_append(s, b"x"), Err(ERR_INVALID_HANDLE));
    assert_eq!(names(&tmp.0), ["db", "other"]);
    assert_eq!(staged::stage(&tmp.0), Err(ERR_INVALID_ARG), "a directory destination");
    assert_eq!(staged::stage(Path::new("/")), Err(ERR_INVALID_ARG), "no file name");
    assert_eq!((durable::close_dir(d), durable::close_dir(od)), (Ok(()), Ok(())));
}

// @sace-calls stage
// @sace-calls staged_sync
// @sace-calls staged_commit
#[test]
fn staged_writes_from_many_threads_each_land_once() {
    let tmp = Arc::new(TempDir::new("dur_staged_mt"));
    let d = durable::open_dir(&tmp.0).expect("dir");
    let workers: Vec<_> = (0..6)
        .map(|w| {
            let tmp = Arc::clone(&tmp);
            thread::spawn(move || {
                let s = staged::stage(&tmp.0.join(format!("f{w}"))).expect("stage");
                staged::staged_append(s, format!("payload {w}").as_bytes()).expect("append");
                staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
                staged::staged_commit(s, d).expect("commit")
            })
        })
        .collect();
    for t in workers {
        assert_ne!(t.join().expect("worker"), Achieved::Degraded);
    }
    assert_eq!(names(&tmp.0), ["f0", "f1", "f2", "f3", "f4", "f5"]);
    assert_eq!(fs::read(tmp.0.join("f3")).ok(), Some(b"payload 3".to_vec()));
    assert_eq!(durable::close_dir(d), Ok(()));
}
