//! Wave 2C `stdlib::ipc` / `stdlib::proc` exports against real sockets and processes: a Unix
//! socket echo across two threads, accept / read timeouts, a `runCapture` that would deadlock any
//! single-threaded pipe pump (> 256 KiB on stdout and stderr while reading > 128 KiB of stdin),
//! timeout kills, output caps, and zero leaked handles or zombie children.
//!
//! Strings and bytes live on the real `sal-native` runtime (`common::link_runtime`). Tests
//! share process-wide handle tables and count child processes, so they run one at a time under
//! [`serial`].

use sal_stdlib_ffi::handles::{ERR_EOF, ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_LIMIT, ERR_NOT_FOUND, ERR_OK, ERR_TIMEOUT};
use sal_stdlib_ffi::ipc_proc::capture::{
    sal_std_proc_cap_close, sal_std_proc_cap_exit, sal_std_proc_cap_stderr, sal_std_proc_cap_stdout, sal_std_proc_run_capture,
};
use sal_stdlib_ffi::ipc_proc::ipc::{
    sal_std_ipc_open_count, sal_std_ipc_unix_accept, sal_std_ipc_unix_bind, sal_std_ipc_unix_connect, sal_std_ipc_unix_listener_close,
    sal_std_ipc_unix_read, sal_std_ipc_unix_set_timeout, sal_std_ipc_unix_shutdown_write, sal_std_ipc_unix_stream_close,
    sal_std_ipc_unix_write,
};
use sal_stdlib_ffi::ipc_proc::proc::{
    sal_std_proc_args_free, sal_std_proc_args_new, sal_std_proc_args_push, sal_std_proc_close, sal_std_proc_kill,
    sal_std_proc_open_count, sal_std_proc_spawn, sal_std_proc_try_wait, sal_std_proc_wait,
};
use sal_stdlib_ffi::rt_bridge::read_sal_bytes;
use std::path::Path;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

mod common;

// @sace-calls sal_str
/// A SAL `String` handle on the real runtime.
fn text(s: &str) -> i64 {
    common::sal_str(s)
}

// @sace-calls sal_bytes
/// A SAL `Bytes` handle on the real runtime.
fn sal_bytes(data: &[u8]) -> i64 {
    common::sal_bytes(data)
}

/// Serializes the tests: handle counts and child-process scans are process-wide.
fn serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    common::link_runtime();
    LOCK.lock().unwrap_or_else(PoisonError::into_inner)
}

// @sace-calls new
/// A fresh private directory for socket files, removed on drop.
fn sock_dir(tag: &str) -> common::TempDir {
    common::TempDir::new(tag)
}

fn path_handle(path: &Path) -> i64 {
    text(path.to_str().expect("UTF-8 temp path"))
}

// @sace-calls call_out
/// Runs an FFI call with an out-param: `(status, value)`.
fn call(f: impl FnOnce(Option<&mut i64>) -> i32) -> (i32, i64) {
    common::call_out(f)
}

fn bind(path: &Path) -> i64 {
    let (status, h) = call(|o| sal_std_ipc_unix_bind(path_handle(path), o));
    assert_eq!(status, ERR_OK, "bind {}", path.display());
    h
}

fn connect(path: &Path) -> i64 {
    let (status, h) = call(|o| sal_std_ipc_unix_connect(path_handle(path), o));
    assert_eq!(status, ERR_OK, "connect {}", path.display());
    h
}

fn write_all(stream: i64, data: &[u8]) {
    let (status, written) = call(|o| sal_std_ipc_unix_write(stream, sal_bytes(data), o));
    assert_eq!((status, written), (ERR_OK, i64::try_from(data.len()).expect("len")));
}

/// One `sal_std_ipc_unix_read`: `(bytes handle, status)`.
fn read(stream: i64, max: i64) -> (i64, i32) {
    let (status, h) = call(|o| sal_std_ipc_unix_read(stream, max, o));
    (h, status)
}

/// Reads until end of stream.
fn read_to_end(stream: i64) -> Vec<u8> {
    let mut all = Vec::new();
    loop {
        let (h, status) = read(stream, 64 * 1024);
        assert_eq!(status, ERR_OK);
        let chunk = read_sal_bytes(h).expect("read result is a live bytes handle");
        if chunk.is_empty() {
            return all;
        }
        all.extend_from_slice(&chunk);
    }
}

/// Direct children of this process (pid, state) from `/proc`; empty where `/proc` is missing.
fn child_processes() -> Vec<(u32, char)> {
    let me = std::process::id().to_string();
    let Ok(entries) = std::fs::read_dir("/proc") else { return Vec::new() };
    entries
        .filter_map(|e| {
            let name = e.ok()?.file_name().into_string().ok()?;
            let pid = name.parse::<u32>().ok()?;
            let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).ok()?;
            let rest = stat.get(stat.rfind(')')? + 2..)?;
            let mut fields = rest.split(' ');
            let state = fields.next()?.chars().next()?;
            (fields.next()? == me).then_some((pid, state))
        })
        .collect()
}

fn assert_no_children() {
    assert_eq!(child_processes(), Vec::new(), "no child may survive or stay a zombie");
}

fn args(list: &[&str]) -> i64 {
    let h = sal_std_proc_args_new();
    assert!(h > 0);
    for a in list {
        assert_eq!(sal_std_proc_args_push(h, text(a)), ERR_OK);
    }
    h
}

/// `runCapture` through the FFI: `Ok((exit, stdout, stderr))` or the error status.
fn run_capture(program: &str, argv: &[&str], input: &[u8], timeout_ms: i64, cap: i64) -> Result<(i64, Vec<u8>, Vec<u8>), i32> {
    let a = args(argv);
    let (status, h) = call(|o| sal_std_proc_run_capture(text(program), a, sal_bytes(input), timeout_ms, cap, o));
    assert_eq!(sal_std_proc_args_free(a), ERR_OK);
    if status != ERR_OK {
        return Err(status);
    }
    let (s1, exit) = call(|o| sal_std_proc_cap_exit(h, o));
    let (s2, out) = call(|o| sal_std_proc_cap_stdout(h, o));
    let (s3, err) = call(|o| sal_std_proc_cap_stderr(h, o));
    assert_eq!((s1, s2, s3), (ERR_OK, ERR_OK, ERR_OK));
    assert_eq!(sal_std_proc_cap_close(h), ERR_OK);
    assert_eq!(sal_std_proc_cap_close(h), ERR_INVALID_HANDLE, "double close");
    assert_eq!(call(|o| sal_std_proc_cap_stderr(h, o)).0, ERR_INVALID_HANDLE, "stale capture");
    assert_eq!(sal_std_proc_cap_stdout(h, None), ERR_INVALID_ARG, "null out-param");
    Ok((exit, read_sal_bytes(out).expect("stdout"), read_sal_bytes(err).expect("stderr")))
}

#[test]
fn unix_echo_round_trip_across_threads() {
    let _guard = serial();
    let base = sal_std_ipc_open_count();
    let dir = sock_dir("echo");
    let path = dir.join("echo.sock");
    let listener = bind(&path);
    let server = thread::spawn(move || {
        let (status, conn) = call(|o| sal_std_ipc_unix_accept(listener, 5000, o));
        assert_eq!(status, ERR_OK);
        let request = read_to_end(conn);
        let reply: Vec<u8> = request.iter().rev().copied().collect();
        write_all(conn, &reply);
        assert_eq!(sal_std_ipc_unix_shutdown_write(conn), ERR_OK);
        assert_eq!(sal_std_ipc_unix_stream_close(conn), ERR_OK);
        request.len()
    });
    let client = connect(&path);
    let payload: Vec<u8> = (0..300_000_u32).map(|i| u8::try_from(i % 251).expect("byte")).collect();
    write_all(client, &payload);
    assert_eq!(sal_std_ipc_unix_shutdown_write(client), ERR_OK, "half close: the reply still flows");
    let reply = read_to_end(client);
    assert_eq!(server.join().expect("server thread"), payload.len());
    assert_eq!(reply, payload.iter().rev().copied().collect::<Vec<_>>());
    assert_eq!(sal_std_ipc_open_count(), base + 2, "listener + client");
    assert_eq!(sal_std_ipc_unix_stream_close(client), ERR_OK);
    assert_eq!(sal_std_ipc_unix_listener_close(listener), ERR_OK);
    assert_eq!(sal_std_ipc_open_count(), base, "zero leaked handles");
    assert!(!path.exists(), "closing the listener removes its socket file");
    std::fs::remove_dir(&dir).expect("socket dir is empty again");
}

#[test]
fn accept_and_read_time_out_cleanly() {
    let _guard = serial();
    let base = sal_std_ipc_open_count();
    let dir = sock_dir("timeout");
    let path = dir.join("t.sock");
    let listener = bind(&path);
    let start = Instant::now();
    let (status, _) = call(|o| sal_std_ipc_unix_accept(listener, 60, o));
    let waited = start.elapsed();
    assert_eq!(status, ERR_TIMEOUT);
    assert!(waited >= Duration::from_millis(55) && waited < Duration::from_secs(2), "{waited:?}");
    let client = connect(&path);
    let (status, server) = call(|o| sal_std_ipc_unix_accept(listener, 0, o));
    assert_eq!(status, ERR_OK, "a pending connection is accepted without a deadline");
    assert_eq!(sal_std_ipc_unix_set_timeout(client, 40, 40), ERR_OK);
    let start = Instant::now();
    assert_eq!(read(client, 16).1, ERR_TIMEOUT);
    assert!(start.elapsed() < Duration::from_secs(2));
    write_all(server, b"late");
    assert_eq!(read_sal_bytes(read(client, 16).0), Some(b"late".to_vec()));
    assert_eq!(sal_std_ipc_unix_stream_close(server), ERR_OK);
    assert_eq!(read_to_end(client), Vec::<u8>::new(), "peer close is end of stream");
    let (status, _) = call(|o| sal_std_ipc_unix_write(client, sal_bytes(&vec![7; 256 * 1024]), o));
    assert_eq!(status, ERR_EOF, "writing to a closed peer is EPIPE, not a signal death");
    let closers: [(i64, extern "C" fn(i64) -> i32); 2] =
        [(client, sal_std_ipc_unix_stream_close), (listener, sal_std_ipc_unix_listener_close)];
    for (h, close) in closers {
        assert_eq!(close(h), ERR_OK);
        assert_eq!(close(h), ERR_INVALID_HANDLE, "double close");
    }
    assert_eq!(sal_std_ipc_open_count(), base);
    std::fs::remove_dir(&dir).expect("socket dir is empty again");
}

#[test]
fn ipc_rejects_bad_arguments_and_stale_handles() {
    let _guard = serial();
    let base = sal_std_ipc_open_count();
    let dir = sock_dir("bad");
    let path = dir.join("b.sock");
    assert_eq!(sal_std_ipc_unix_bind(path_handle(&path), None), ERR_INVALID_ARG, "null out-param");
    assert!(!path.exists(), "nothing was bound for a null out-param");
    assert_eq!(call(|o| sal_std_ipc_unix_bind(text(""), o)).0, ERR_INVALID_ARG);
    assert_eq!(call(|o| sal_std_ipc_unix_bind(0, o)).0, ERR_INVALID_ARG, "not a string handle");
    assert_eq!(call(|o| sal_std_ipc_unix_bind(text(&"x".repeat(200)), o)).0, ERR_INVALID_ARG, "path longer than sun_path");
    assert_eq!(call(|o| sal_std_ipc_unix_bind(path_handle(&dir.join("no/such/dir.sock")), o)).0, ERR_NOT_FOUND);
    assert_eq!(call(|o| sal_std_ipc_unix_connect(path_handle(&path), o)).0, ERR_NOT_FOUND);
    let listener = bind(&path);
    assert_eq!(call(|o| sal_std_ipc_unix_bind(path_handle(&path), o)).0, ERR_IO, "address in use");
    let client = connect(&path);
    for bad in [0, -5] {
        assert_eq!(read(client, bad).1, ERR_INVALID_ARG, "max_bytes {bad}");
    }
    // Listener and stream tables number their handles independently, so probe a never-issued one.
    assert_eq!(call(|o| sal_std_ipc_unix_accept(listener + 1_000_000, 10, o)).0, ERR_INVALID_HANDLE, "an unknown listener");
    assert_eq!(read(client + 1_000_000, 10).1, ERR_INVALID_HANDLE, "an unknown stream");
    assert_eq!(sal_std_ipc_unix_stream_close(client), ERR_OK);
    assert_eq!(read(client, 10).1, ERR_INVALID_HANDLE, "stale stream");
    assert_eq!(sal_std_ipc_unix_set_timeout(client, 1, 1), ERR_INVALID_HANDLE);
    assert_eq!(sal_std_ipc_unix_shutdown_write(client), ERR_INVALID_HANDLE);
    assert_eq!(sal_std_ipc_unix_listener_close(listener), ERR_OK);
    assert_eq!(call(|o| sal_std_ipc_unix_accept(listener, 10, o)).0, ERR_INVALID_HANDLE, "stale listener");
    assert_eq!(sal_std_ipc_open_count(), base);
    std::fs::remove_dir(&dir).expect("socket dir is empty again");
}

#[test]
fn run_capture_is_deadlock_free_under_full_pipes() {
    let _guard = serial();
    let base = sal_std_proc_open_count();
    let input: Vec<u8> = (0..140_000_u32).map(|i| b'a' + u8::try_from(i % 26).expect("letter")).collect();
    // The child fills stderr, then stdout (270 000 bytes each, ~4x a pipe buffer) before it
    // reads a single stdin byte, then copies stdin to both: any single-threaded pump that
    // writes stdin first, or drains one stream at a time, blocks forever.
    let script = "head -c 270000 /dev/zero >&2; head -c 270000 /dev/zero; tee /dev/stderr";
    let start = Instant::now();
    let (exit, out, err) = run_capture("sh", &["-c", script], &input, 20_000, 16 * 1024 * 1024).expect("capture");
    assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    assert_eq!(exit, 0);
    for (name, stream) in [("stdout", &out), ("stderr", &err)] {
        assert_eq!(stream.len(), 270_000 + input.len(), "{name}");
        assert!(stream.get(..270_000).is_some_and(|z| z.iter().all(|b| *b == 0)), "{name}");
        assert_eq!(stream.get(270_000..), Some(&input[..]), "{name}");
    }
    assert_eq!(sal_std_proc_open_count(), base);
    assert_no_children();
}

#[test]
fn run_capture_timeout_kills_and_reaps_fast() {
    let _guard = serial();
    let base = sal_std_proc_open_count();
    let start = Instant::now();
    assert_eq!(run_capture("sleep", &["60"], b"", 100, 1024), Err(ERR_TIMEOUT));
    let took = start.elapsed();
    assert!(took < Duration::from_millis(500), "timeout kill took {took:?}");
    assert_eq!(sal_std_proc_open_count(), base);
    assert_no_children();
}

#[test]
fn run_capture_caps_output_and_reports_exit_codes() {
    let _guard = serial();
    let base = sal_std_proc_open_count();
    let start = Instant::now();
    assert_eq!(run_capture("head", &["-c", "100000000", "/dev/zero"], b"", 20_000, 65_536), Err(ERR_LIMIT));
    assert!(start.elapsed() < Duration::from_secs(5), "the cap kills the runaway child at once");
    let (exit, out, err) = run_capture("sh", &["-c", "cat; echo oops >&2; exit 7"], b"in\n", 10_000, 1024).expect("capture");
    assert_eq!((exit, out.as_slice(), err.as_slice()), (7, &b"in\n"[..], &b"oops\n"[..]));
    let (exit, out, _) = run_capture("sh", &["-c", "kill -9 $$"], b"", 10_000, 1024).expect("capture");
    assert_eq!((exit, out.len()), (137, 0), "signal death is 128 + signal");
    let (exit, _, _) = run_capture("true", &[], &vec![1; 300_000], 10_000, 1024).expect("unread stdin is fine");
    assert_eq!(exit, 0);
    assert_eq!(run_capture("/nonexistent/sal-w2c-missing", &[], b"", 1000, 1024), Err(ERR_NOT_FOUND));
    for bad_cap in [0, -1, (1 << 30) + 1] {
        assert_eq!(run_capture("true", &[], b"", 1000, bad_cap), Err(ERR_INVALID_ARG), "cap {bad_cap}");
    }
    assert_eq!(sal_std_proc_open_count(), base);
    assert_no_children();
}

#[test]
fn child_lifecycle_never_leaks_zombies() {
    let _guard = serial();
    let base = sal_std_proc_open_count();
    let a = args(&["60"]);
    let (status, child) = call(|o| sal_std_proc_spawn(text("sleep"), a, o));
    assert_eq!(status, ERR_OK);
    assert_eq!(call(|o| sal_std_proc_try_wait(child, o)).0, ERR_TIMEOUT, "still running");
    let start = Instant::now();
    assert_eq!(call(|o| sal_std_proc_wait(child, 50, o)).0, ERR_TIMEOUT);
    assert!(start.elapsed() >= Duration::from_millis(45) && start.elapsed() < Duration::from_secs(2));
    assert_eq!(sal_std_proc_kill(child), ERR_OK);
    assert_eq!(call(|o| sal_std_proc_try_wait(child, o)), (ERR_OK, 137));
    assert_eq!(sal_std_proc_kill(child), ERR_OK, "killing a reaped child is a no-op");
    assert_eq!(sal_std_proc_close(child), ERR_OK);
    assert_eq!(sal_std_proc_close(child), ERR_INVALID_HANDLE, "double close");
    let (_, running) = call(|o| sal_std_proc_spawn(text("sleep"), a, o));
    assert_eq!(child_processes().len(), 1);
    assert_eq!(sal_std_proc_close(running), ERR_OK, "close kills and reaps a running child");
    assert_no_children();
    assert_eq!(sal_std_proc_args_free(a), ERR_OK);
    assert_eq!(sal_std_proc_args_free(a), ERR_INVALID_HANDLE);
    let e = args(&["-c", "exit 5"]);
    let (_, quick) = call(|o| sal_std_proc_spawn(text("sh"), e, o));
    assert_eq!(call(|o| sal_std_proc_wait(quick, 0, o)), (ERR_OK, 5), "no deadline: wait until exit");
    assert_eq!(call(|o| sal_std_proc_wait(quick, 0, o)), (ERR_OK, 5), "the exit code stays readable");
    assert_eq!(sal_std_proc_close(quick), ERR_OK);
    assert_eq!(sal_std_proc_args_free(e), ERR_OK);
    let (_, no_args) = call(|o| sal_std_proc_spawn(text("true"), 0, o));
    assert_eq!(call(|o| sal_std_proc_wait(no_args, 5000, o)), (ERR_OK, 0), "args handle 0 means no arguments");
    assert_eq!(sal_std_proc_close(no_args), ERR_OK);
    assert_eq!(call(|o| sal_std_proc_spawn(text("/nonexistent/sal-w2c"), 0, o)).0, ERR_NOT_FOUND);
    assert_eq!(call(|o| sal_std_proc_spawn(text(""), 0, o)).0, ERR_INVALID_ARG);
    assert_eq!(call(|o| sal_std_proc_spawn(text("true"), 999_999, o)).0, ERR_INVALID_HANDLE, "unknown args handle");
    assert_eq!(sal_std_proc_spawn(text("true"), 0, None), ERR_INVALID_ARG);
    assert_eq!(sal_std_proc_args_push(999_999, text("x")), ERR_INVALID_HANDLE);
    assert_eq!(sal_std_proc_open_count(), base);
    assert_no_children();
}

#[test]
fn jit_registry_lists_every_ipc_and_proc_export_once() {
    let names: Vec<&str> = sal_stdlib_ffi::stdlib_jit_symbols().iter().map(|(n, _)| *n).collect();
    let ours: Vec<&str> = names.iter().copied().filter(|n| n.starts_with("sal_std_ipc_") || n.starts_with("sal_std_proc_")).collect();
    assert_eq!(ours.len(), 24, "{ours:?}");
    for n in &ours {
        assert_eq!(names.iter().filter(|m| *m == n).count(), 1, "{n} is registered once");
    }
    assert!(sal_stdlib_ffi::stdlib_jit_symbols().iter().all(|(_, p)| !p.is_null()));
}
