//! `stdlib::proc::runCapture`: run a child with piped stdin / stdout / stderr, deadlock-free.

use super::proc::{ProcChild, proc_command};
use crate::ffi_helpers::{Backoff, deadline_after, io_status, put_bytes};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, ERR_LIMIT, ERR_OK, ERR_TIMEOUT, HandleTable};
use crate::rt_bridge::read_sal_bytes;
use std::io::{ErrorKind, Read, Write};
use std::process::{ChildStdin, Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

/// The `runCapture` per-stream output cap SAL passes by default (16 MiB).
pub const PROC_DEFAULT_CAPTURE: i64 = 16 * 1024 * 1024;

/// Largest accepted `max_output_bytes` (1 GiB per stream).
pub const PROC_MAX_CAPTURE: i64 = 1024 * 1024 * 1024;

/// How long a failed capture waits for its pump threads after killing the child.
pub const CAPTURE_GRACE: Duration = Duration::from_millis(200);

/// Read size of the stdout / stderr pumps.
const CAPTURE_CHUNK: usize = 64 * 1024;

/// A finished `runCapture`: exit code and the captured output streams.
struct ProcCapture {
    exit_code: i64,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

static CAPTURES: HandleTable<ProcCapture> = HandleTable::new();

/// One output pump's result: the captured bytes, or an `ERR_*` status.
type Drained = Result<Vec<u8>, i32>;

// @sace-calls io_status
/// Drains `src` until end of stream. Past `cap` bytes it sets `over` and stops (`ERR_LIMIT`).
fn capture_drain(mut src: impl Read, cap: usize, over: &AtomicBool) -> Drained {
    let mut buf = Vec::new();
    let mut chunk = vec![0_u8; CAPTURE_CHUNK];
    loop {
        match src.read(&mut chunk) {
            Ok(0) => return Ok(buf),
            Ok(n) => {
                if buf.len().saturating_add(n) > cap {
                    over.store(true, Ordering::Release);
                    return Err(ERR_LIMIT);
                }
                buf.extend_from_slice(chunk.get(..n).unwrap_or_default());
            }
            Err(err) if err.kind() == ErrorKind::Interrupted => {}
            Err(err) => return Err(io_status(&err)),
        }
    }
}

/// Feeds `input` to the child, then closes stdin so it sees end of file.
fn capture_feed(mut dst: ChildStdin, input: &[u8]) {
    let _ = dst.write_all(input);
}

/// The three pump threads of one capture.
struct CapturePumps {
    writer: JoinHandle<()>,
    stdout: JoinHandle<Drained>,
    stderr: JoinHandle<Drained>,
}

/// Starts a named pump thread.
fn capture_thread<T: Send + 'static>(name: &str, work: impl FnOnce() -> T + Send + 'static) -> Result<JoinHandle<T>, i32> {
    thread::Builder::new().name(name.to_string()).spawn(work).map_err(|e| io_status(&e))
}

// @sace-calls capture_thread
// @sace-calls take_pipes
// @sace-calls capture_feed
// @sace-calls capture_drain
/// Takes the child's three pipes and starts a thread on each.
fn capture_start(child: &mut ProcChild, input: Vec<u8>, cap: usize, over: &Arc<AtomicBool>) -> Result<CapturePumps, i32> {
    let (Some(stdin), Some(stdout), Some(stderr)) = child.take_pipes() else { return Err(ERR_IO) };
    let writer = capture_thread("sal-proc-stdin", move || capture_feed(stdin, &input))?;
    let flag = Arc::clone(over);
    let stdout = capture_thread("sal-proc-stdout", move || capture_drain(stdout, cap, &flag))?;
    let flag = Arc::clone(over);
    let stderr = capture_thread("sal-proc-stderr", move || capture_drain(stderr, cap, &flag))?;
    Ok(CapturePumps { writer, stdout, stderr })
}

// @sace-calls new
// @sace-calls pause
/// Whether every pump finished before `deadline` (`None`: wait as long as it takes).
fn capture_settle(pumps: &CapturePumps, deadline: Option<Instant>) -> bool {
    let mut backoff = Backoff::new();
    loop {
        if pumps.writer.is_finished() && pumps.stdout.is_finished() && pumps.stderr.is_finished() {
            return true;
        }
        if !backoff.pause(deadline) {
            return false;
        }
    }
}

/// Joins a finished output pump; a panicked pump is `ERR_IO`.
fn capture_join(pump: JoinHandle<Drained>) -> Drained {
    pump.join().unwrap_or(Err(ERR_IO))
}

// @sace-calls new
// @sace-calls pause
// @sace-calls poll
// @sace-calls kill_reap
// @sace-calls io_status
/// Polls the child until it exits (its code). Past `deadline` (`ERR_TIMEOUT`) or once a pump
/// hit the output cap (`ERR_LIMIT`) it kills and reaps the child.
fn capture_wait(child: &mut ProcChild, deadline: Option<Instant>, over: &AtomicBool) -> Result<i64, i32> {
    let mut backoff = Backoff::new();
    loop {
        if over.load(Ordering::Acquire) {
            let _ = child.kill_reap();
            return Err(ERR_LIMIT);
        }
        match child.poll() {
            Ok(Some(code)) => return Ok(code),
            Ok(None) => {}
            Err(err) => return Err(io_status(&err)),
        }
        if !backoff.pause(deadline) {
            let _ = child.kill_reap();
            return Err(ERR_TIMEOUT);
        }
    }
}

// @sace-calls capture_settle
// @sace-calls capture_join
/// Collects both output streams once the child is gone, within `deadline`.
fn capture_collect(pumps: CapturePumps, deadline: Option<Instant>) -> Result<(Vec<u8>, Vec<u8>), i32> {
    if !capture_settle(&pumps, deadline) {
        return Err(ERR_TIMEOUT);
    }
    let _ = pumps.writer.join();
    let stdout = capture_join(pumps.stdout);
    let stderr = capture_join(pumps.stderr);
    Ok((stdout?, stderr?))
}

// @sace-calls new
// @sace-calls capture_start
// @sace-calls capture_wait
// @sace-calls capture_collect
// @sace-calls capture_settle
// @sace-calls io_status
/// Runs `cmd` to completion with captured pipes.
fn capture_run(mut cmd: Command, input: Vec<u8>, deadline: Option<Instant>, cap: usize) -> Result<ProcCapture, i32> {
    cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut child = ProcChild::new(cmd.spawn().map_err(|e| io_status(&e))?);
    let over = Arc::new(AtomicBool::new(false));
    let pumps = capture_start(&mut child, input, cap, &over)?;
    match capture_wait(&mut child, deadline, &over) {
        Ok(exit_code) => {
            let (stdout, stderr) = capture_collect(pumps, deadline)?;
            Ok(ProcCapture { exit_code, stdout, stderr })
        }
        Err(code) => {
            let _ = capture_settle(&pumps, Instant::now().checked_add(CAPTURE_GRACE));
            Err(code)
        }
    }
}

// @sace-calls proc_command
// @sace-calls capture_run
// @sace-calls deadline_after
/// Runs `program` with argv buffer `args`, `stdin_bytes`, `timeout_ms`, and `max_output_bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_run_capture(
    program: i64,
    args: i64,
    stdin_bytes: i64,
    timeout_ms: i64,
    max_output_bytes: i64,
    out_cap: Option<&mut i64>,
) -> i32 {
    let Some(slot) = out_cap else { return ERR_INVALID_ARG };
    let Some(cap) = usize::try_from(max_output_bytes).ok().filter(|c| *c > 0 && max_output_bytes <= PROC_MAX_CAPTURE) else {
        return ERR_INVALID_ARG;
    };
    let Some(input) = read_sal_bytes(stdin_bytes) else { return ERR_INVALID_ARG };
    let result = proc_command(program, args).and_then(|cmd| capture_run(cmd, input, deadline_after(timeout_ms), cap));
    match result {
        Ok(done) => CAPTURES.insert_out(done, slot),
        Err(code) => code,
    }
}

/// The exit code of capture `cap` (`128 + signal` for a signal death).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_cap_exit(cap: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match CAPTURES.with(cap, |c| c.exit_code) {
        Some(code) => {
            *slot = code;
            ERR_OK
        }
        None => ERR_INVALID_HANDLE,
    }
}

// @sace-calls put_bytes
/// Copies one captured stream of `cap` into a fresh SAL `Bytes` written to `out`.
fn capture_bytes(cap: i64, out: Option<&mut i64>, pick: fn(&ProcCapture) -> &[u8]) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    CAPTURES.with(cap, |c| put_bytes(slot, pick(c))).unwrap_or(ERR_INVALID_HANDLE)
}

// @sace-calls capture_bytes
/// The captured standard output of `cap` as a fresh SAL `Bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_cap_stdout(cap: i64, out: Option<&mut i64>) -> i32 {
    capture_bytes(cap, out, |c| &c.stdout)
}

// @sace-calls capture_bytes
/// The captured standard error of `cap` as a fresh SAL `Bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_cap_stderr(cap: i64, out: Option<&mut i64>) -> i32 {
    capture_bytes(cap, out, |c| &c.stderr)
}

/// Frees capture `cap`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_cap_close(cap: i64) -> i32 {
    CAPTURES.remove_status(cap)
}

/// Live capture handles.
pub(crate) fn capture_count() -> i64 {
    CAPTURES.live_count()
}
