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

const EXIT: &str = "function exitSeven() returns Int effects [io]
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
  let mut count = 0
  let mut done = false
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
