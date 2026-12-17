//! Wave 2A durable `stdlib::fs` audit regressions: opening a FIFO never hangs, appends through
//! two handles on one file serialize, a handle of one kind is dead for every other kind, a
//! staged write stays in the canonical directory it started in, replacement temp files start
//! private and a link destination's target never lends its permissions, and injected directory
//! sync faults never outlive their guard.

use super::common::TempDir;
use super::temp_leftovers;
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_OK};
use sal_stdlib_ffi::os_fs::durable::{self, SyncStrength};
use sal_stdlib_ffi::os_fs::durable_ffi::sal_std_fs_reset_dir_sync_failures_for_test;
use sal_stdlib_ffi::os_fs::fs::write_atomic;
use sal_stdlib_ffi::os_fs::{fs_handles, staged};
use std::fs;
use std::os::unix::fs::{PermissionsExt, symlink};
use std::path::Path;
use std::process::Command;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

/// The permission bits of `path` (not following a link).
fn mode(path: &Path) -> u32 {
    fs::symlink_metadata(path).map_or(0, |m| m.permissions().mode() & 0o777)
}

/// Sets the permission bits of `path`.
fn chmod(path: &Path, bits: u32) {
    fs::set_permissions(path, fs::Permissions::from_mode(bits)).expect("chmod");
}

// @sace-calls open_dir
// @sace-calls sync_dir_path
// @sace-calls open_file
// @sace-calls stage
#[test]
fn opening_a_fifo_is_refused_at_once_instead_of_hanging() {
    let tmp = TempDir::new("dur_fifo");
    let fifo = tmp.0.join("pipe");
    match Command::new("mkfifo").arg(&fifo).status() {
        Ok(status) if status.success() => {}
        other => {
            eprintln!("mkfifo unavailable ({other:?}); skipped the FIFO case");
            return;
        }
    }
    let (tx, rx) = mpsc::channel();
    let probe = fifo.clone();
    thread::spawn(move || {
        let dir = (durable::open_dir(&probe), durable::sync_dir_path(&probe, SyncStrength::Ordered).map(drop));
        let _ = tx.send((dir, durable::open_file(&probe, false), staged::stage(&probe.join("f"))));
    });
    let got = rx.recv_timeout(Duration::from_secs(10)).expect("opening a FIFO blocked waiting for a writer");
    assert_eq!(got, ((Err(ERR_INVALID_ARG), Err(ERR_INVALID_ARG)), Err(ERR_INVALID_ARG), Err(ERR_INVALID_ARG)));
}

// @sace-calls open_file
// @sace-calls append_all
// @sace-calls close_file
// @sace-calls inode_gate_count
#[test]
fn appends_through_distinct_handles_on_one_file_never_tear() {
    let tmp = TempDir::new("dur_two_handles");
    let path = tmp.0.join("log");
    let a = durable::open_file(&path, true).expect("create");
    fs::hard_link(&path, tmp.0.join("alias")).expect("hard link");
    let b = durable::open_file(&path, false).expect("second handle, same path");
    let c = durable::open_file(&tmp.0.join("alias"), false).expect("third handle, another path");
    let workers: Vec<_> = (0..9_u8)
        .map(|w| {
            let h = [a, b, c][usize::from(w % 3)];
            thread::spawn(move || (0..40_u8).map(|i| durable::append_all(h, &[w, i, w, i, w, i, w, i]).expect("append")).collect::<Vec<i64>>())
        })
        .collect();
    let mut offsets: Vec<i64> = workers.into_iter().flat_map(|t| t.join().expect("worker")).collect();
    offsets.sort_unstable();
    assert_eq!(offsets, (0..360).map(|i| i * 8).collect::<Vec<i64>>(), "every append got its own 8-byte slot");
    let all = fs::read(&path).expect("read back");
    assert_eq!(all.len(), 2880);
    assert!(all.chunks(8).all(|r| r[0] == r[2] && r[1] == r[3] && r[..4] == r[4..]), "a torn record");
    assert_eq!([a, b, c].map(durable::close_file), [Ok(()), Ok(()), Ok(())]);
    // Gates of closed files are pruned instead of piling up.
    for i in 0..200 {
        let h = durable::open_file(&tmp.0.join(format!("g{i}")), true).expect("create");
        assert_eq!(durable::close_file(h), Ok(()));
    }
    assert!(fs_handles::inode_gate_count() < 100, "{} gates kept", fs_handles::inode_gate_count());
}

// @sace-calls open_file
// @sace-calls open_dir
// @sace-calls stage
// @sace-calls staged_commit
#[test]
fn a_handle_of_one_kind_is_invalid_for_every_other_kind() {
    let tmp = TempDir::new("dur_kinds");
    let f = durable::open_file(&tmp.0.join("f"), true).expect("file");
    let d = durable::open_dir(&tmp.0).expect("dir");
    let s = staged::stage(&tmp.0.join("s")).expect("stage");
    for h in [d, s] {
        assert_eq!((durable::read_exact_at(h, 0, 0), durable::write_all_at(h, 0, b"x")), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
        assert_eq!((durable::append_all(h, b"x"), durable::file_len(h)), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
        assert_eq!((durable::truncate(h, 0), durable::close_file(h)), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
        assert_eq!(durable::sync_handle(h, SyncStrength::Ordered), Err(ERR_INVALID_HANDLE));
    }
    for h in [f, s] {
        assert_eq!((durable::sync_dir(h, SyncStrength::Ordered), durable::close_dir(h)), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
    }
    for h in [f, d] {
        assert_eq!((staged::staged_append(h, b"x"), staged::staged_write_at(h, 0, b"x")), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
        assert_eq!((staged::staged_sync(h, SyncStrength::Ordered), staged::staged_abort(h)), (Err(ERR_INVALID_HANDLE), Err(ERR_INVALID_HANDLE)));
        assert_eq!(staged::staged_commit(h, d), Err(ERR_INVALID_HANDLE));
    }
    staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
    assert_eq!(staged::staged_commit(s, f), Err(ERR_INVALID_HANDLE), "a File handle is not a Dir");
    assert_eq!(durable::file_len(f), Ok(0), "the wrong-kind calls left the file open");
    assert_eq!((durable::close_file(f), durable::close_dir(d)), (Ok(()), Ok(())));
    assert!(temp_leftovers(&tmp.0).is_empty(), "{:?}", temp_leftovers(&tmp.0));
}

// @sace-calls stage
// @sace-calls staged_append
// @sace-calls staged_sync
// @sace-calls staged_commit
// @sace-calls staged_abort
// @sace-calls write_atomic
#[test]
fn a_staged_write_stays_in_the_canonical_directory_it_started_in() {
    let tmp = TempDir::new("dur_canon");
    let (a, b, cur) = (tmp.0.join("a"), tmp.0.join("b"), tmp.0.join("cur"));
    fs::create_dir(&a).expect("mkdir a");
    fs::create_dir(&b).expect("mkdir b");
    symlink(&a, &cur).expect("link");
    let d = durable::open_dir(&a).expect("dir a");
    let s = staged::stage(&cur.join("db")).expect("stage through the link");
    fs::remove_file(&cur).expect("unlink");
    symlink(&b, &cur).expect("retarget the link");
    staged::staged_append(s, b"payload").expect("append");
    staged::staged_sync(s, SyncStrength::Ordered).expect("sync");
    assert!(staged::staged_commit(s, d).is_ok(), "the commit lands where the write was staged");
    assert_eq!(fs::read(a.join("db")).ok(), Some(b"payload".to_vec()));
    assert_eq!(fs::read_dir(&b).map(Iterator::count).ok(), Some(0), "nothing reached the new link target");
    let s = staged::stage(&cur.join("db2")).expect("stage into b");
    fs::remove_file(&cur).expect("unlink");
    symlink(&a, &cur).expect("retarget the link back");
    assert_eq!(staged::staged_abort(s), Ok(()));
    assert!(temp_leftovers(&a).is_empty() && temp_leftovers(&b).is_empty(), "{:?} {:?}", temp_leftovers(&a), temp_leftovers(&b));
    for bad in ["db/", "db/.", "new/", "."] {
        assert_eq!(staged::stage(&a.join(bad)), Err(ERR_INVALID_ARG), "{bad}");
        assert!(write_atomic(&a.join(bad), b"x").is_err(), "{bad}");
    }
    assert!(!a.join("new").exists() && temp_leftovers(&a).is_empty());
    assert_eq!(durable::close_dir(d), Ok(()));
}

// @sace-calls stage
// @sace-calls staged_abort
// @sace-calls write_atomic
// @sace-calls mode
// @sace-calls chmod
#[test]
fn replacement_temps_start_private_and_links_never_lend_permissions() {
    let tmp = TempDir::new("dur_perms");
    let secret = tmp.0.join("secret");
    fs::write(&secret, b"s").expect("write");
    for bits in [0o600, 0o640, 0o400] {
        chmod(&secret, bits);
        let s = staged::stage(&secret).expect("stage");
        let temps = temp_leftovers(&tmp.0);
        assert_eq!(temps.len(), 1, "{temps:?}");
        assert_eq!(mode(&tmp.0.join(&temps[0])), bits, "the temp file has the replaced file's bits");
        assert_eq!(staged::staged_abort(s), Ok(()));
    }
    let target = tmp.0.join("target");
    fs::write(&target, b"t").expect("write");
    chmod(&target, 0o604);
    let link = tmp.0.join("link");
    symlink(&target, &link).expect("symlink");
    write_atomic(&link, b"new").expect("replace the link");
    write_atomic(&tmp.0.join("fresh"), b"f").expect("a new file");
    assert!(fs::symlink_metadata(&link).is_ok_and(|m| m.is_file()), "the link itself was replaced");
    assert_eq!(mode(&link), mode(&tmp.0.join("fresh")), "a new file's default bits, not the link target's");
    assert_eq!((fs::read(&target).ok(), mode(&target)), (Some(b"t".to_vec()), 0o604), "the target is untouched");
}

// @sace-calls dir_sync_fault_guard
// @sace-calls fail_next_dir_sync_for_test
// @sace-calls sal_std_fs_reset_dir_sync_failures_for_test
// @sace-calls sync_dir
#[test]
fn injected_directory_sync_faults_never_outlive_their_guard() {
    let tmp = TempDir::new("dur_faults");
    let d = durable::open_dir(&tmp.0).expect("dir");
    {
        let _faults = durable::dir_sync_fault_guard();
        durable::fail_next_dir_sync_for_test();
        durable::fail_next_dir_sync_for_test();
        assert_eq!(durable::sync_dir(d, SyncStrength::PowerLoss), Err(ERR_IO));
    }
    assert!(durable::sync_dir(d, SyncStrength::PowerLoss).is_ok(), "the guard cleared the pending fault");
    durable::fail_next_dir_sync_for_test();
    assert_eq!(sal_std_fs_reset_dir_sync_failures_for_test(), ERR_OK);
    assert!(durable::sync_dir(d, SyncStrength::Ordered).is_ok(), "the export cleared it too");
    let unwound = std::panic::catch_unwind(|| {
        let _faults = durable::dir_sync_fault_guard();
        durable::fail_next_dir_sync_for_test();
        panic!("a failing test body");
    });
    assert!(unwound.is_err());
    assert!(durable::sync_dir(d, SyncStrength::Ordered).is_ok(), "cleared while unwinding");
    assert_eq!(durable::close_dir(d), Ok(()));
}
