//! End to end through the real `sal` binary (`$SAL_BIN`, else `sal` next to the test's
//! `deps` directory, which `cargo build -p sal-cli` produces): the stored `stdlib/os` and
//! `stdlib/fs` sources check, a dropped `FileLock` is a compile-time error, `exit` sets the
//! process status, and `stdinReadLine` reads a pipe line by line.
//!
//! Without a built `sal` these tests print why and return early. The `sal-cli` crate depends on
//! this one, so it cannot be a build dependency here.

use super::common::{TempDir, run_sal, sal_bin};
use std::path::PathBuf;

const PROBE: &str = "function argCount() returns Int effects [io]
do
  return stdlib::os::sal_std_os_arg_count()
end
";

// @sace-calls sal_bin
fn os_fs_sal() -> Option<PathBuf> {
    sal_bin("os_fs cli", Some(("argCount", PROBE)))
}

const LEAK: &str = "function leakLock(p: String) returns Int effects [io]
do
  match stdlib::fs::lockFile(p, stdlib::fs::LockMode::Exclusive)
    case Ok(lock)
      return 1
    case Err(_)
      return 0
  end
end
";

const RELEASE: &str = "function releaseLock(p: String) returns Int effects [io]
do
  match stdlib::fs::lockFile(p, stdlib::fs::LockMode::Exclusive)
    case Ok(lock)
      let _ = stdlib::fs::unlock(take lock)
      return 1
    case Err(_)
      return 0
  end
end
";

const DISCARD: &str = "function discardLock(p: String) returns Int effects [io]
do
  let r = stdlib::fs::tryLockFile(p, stdlib::fs::LockMode::Shared)
  return 0
end
";

// @sace-calls os_fs_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn a_dropped_file_lock_is_a_compile_time_error() {
    let Some(bin) = os_fs_sal() else { return };
    let (_d, ok) = TempDir::with_app("lock_ok", RELEASE);
    let (out, text) = run_sal(&bin, &["check", &ok.to_string_lossy()], None);
    assert!(out.status.success(), "stdlib/os + stdlib/fs + a released lock must check:\n{text}");
    for (tag, src, fn_name) in [("lock_leak", LEAK, "leakLock"), ("lock_discard", DISCARD, "discardLock")] {
        let (_d, bad) = TempDir::with_app(tag, src);
        let (out, text) = run_sal(&bin, &["check", &bad.to_string_lossy()], None);
        assert!(!out.status.success(), "{fn_name}: a leaked `must record FileLock` must not check:\n{text}");
        assert!(text.contains("must") || text.contains("linear") || text.contains("consume"), "{fn_name}: {text}");
    }
}

const DURABLE_OK: &str = "function finish(take s: stdlib::fs::SyncedWrite, edit d: stdlib::fs::Dir) returns Int effects [io]
do
  return match stdlib::fs::commitRename(take s, edit d)
    case Ok(_)
      1
    case Err(_)
      0
  end
end

function unwrapStaged(take r: Result<stdlib::fs::StagedWrite, stdlib::fs::FsError>) returns stdlib::fs::StagedWrite
do
  match r
    case Ok(s)
      return s
    case Err(_)
      return stdlib::fs::StagedWrite(handle: 0)
  end
end

function replace(p: String, edit d: stdlib::fs::Dir) returns Int effects [alloc, io]
do
  let r = stdlib::fs::stageWrite(p)
  var s = unwrapStaged(take r)
  let _ = stdlib::fs::stagedWriteAll(edit s, bytesFromString(\"x\"))
  match stdlib::fs::syncStaged(take s, stdlib::fs::SyncStrength::PowerLoss)
    case Ok(synced)
      return finish(take synced, edit d)
    case Err(_)
      return 0
  end
end

function closeIt(take f: stdlib::fs::File) returns Int effects [io]
do
  let _ = stdlib::fs::close(take f)
  return 1
end
";

const LEAK_FILE: &str = "function leakFile(p: String) returns Int effects [io]
do
  match stdlib::fs::createFile(p)
    case Ok(f)
      return 1
    case Err(_)
      return 0
  end
end
";

const DROP_STAGED: &str = "function dropStaged(take s: stdlib::fs::StagedWrite) returns Int effects [io]
do
  return 0
end
";

const UNSYNCED_COMMIT: &str = "function commitUnsynced(take s: stdlib::fs::StagedWrite, edit d: stdlib::fs::Dir) returns Int effects [io]
do
  let _ = stdlib::fs::commitRename(take s, edit d)
  return 0
end
";

const RAW_HOOK: &str = "function poisonDirSync() returns Int effects [io]
do
  let _ = stdlib::fs::sal_std_fs_fail_next_dir_sync_for_test()
  return 0
end
";

const RAW_OPEN: &str = "function rawOpen(p: String) returns Int effects [io]
do
  return match stdlib::fs::sal_std_fs_file_open(p, 1)
    case Ok(h)
      h
    case Err(_)
      0
  end
end
";

// @sace-calls os_fs_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn durable_handles_are_linear_and_commit_needs_a_sync() {
    let Some(bin) = os_fs_sal() else { return };
    let (_d, ok) = TempDir::with_app("durable_ok", DURABLE_OK);
    let (out, text) = run_sal(&bin, &["check", &ok.to_string_lossy()], None);
    assert!(out.status.success(), "stage -> sync -> commitRename must check:\n{text}");
    let cases = [("leak_file", LEAK_FILE, "must"), ("drop_staged", DROP_STAGED, "must"), ("unsynced", UNSYNCED_COMMIT, "SyncedWrite")];
    // The raw durable externs (and the fault-injection hook) are private to `stdlib.fs`.
    let private = [("raw_hook", RAW_HOOK, "is private to namespace `stdlib.fs`"), ("raw_open", RAW_OPEN, "is private to namespace `stdlib.fs`")];
    for (tag, src, want) in cases.into_iter().chain(private) {
        let (_d, bad) = TempDir::with_app(tag, src);
        let (out, text) = run_sal(&bin, &["check", &bad.to_string_lossy()], None);
        assert!(!out.status.success(), "{tag}: must not check:\n{text}");
        assert!(text.contains(want), "{tag}: expected `{want}` in:\n{text}");
    }
}

const EXIT: &str ="function exitSeven() returns Int effects [io]
do
  let _ = stdlib::os::stdoutWrite(\"bye\\n\")
  stdlib::os::exit(7)
  return 0
end
";

// @sace-calls os_fs_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn exit_sets_the_process_status_after_flushing() {
    let Some(bin) = os_fs_sal() else { return };
    let (_d, app) = TempDir::with_app("exit", EXIT);
    let (out, text) = run_sal(&bin, &["run", &app.to_string_lossy(), "exitSeven"], None);
    assert_eq!(out.status.code(), Some(7), "{text}");
    assert!(String::from_utf8_lossy(&out.stdout).contains("bye\n"), "{text}");
    assert!(!text.contains("exitSeven([]) ="), "exit never returns: {text}");
}

const ECHO: &str = "function echoLines() returns Int effects [io, alloc]
do
  var count = 0
  var done = false
  while not done
    match stdlib::os::stdinReadLine()
      case Ok(line)
        match line
          case Some(text)
            count = count + 1
            let _ = stdlib::os::stdoutWrite(stringConcat(stringConcat(\"<\", text), \">\"))
          case None
            done = true
        end
      case Err(_)
        count = -1000
        done = true
    end
  end
  return count
end
";

// @sace-calls os_fs_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn stdin_read_line_reads_a_pipe_to_eof() {
    let Some(bin) = os_fs_sal() else { return };
    let (_d, app) = TempDir::with_app("stdin", ECHO);
    let (out, text) = run_sal(&bin, &["run", &app.to_string_lossy(), "echoLines"], Some(b"ab\ncd\r\n\nlast"));
    assert!(out.status.success(), "{text}");
    assert!(text.contains("<ab><cd><><last>"), "{text}");
    assert!(text.contains("echoLines([]) = 4"), "{text}");
}
