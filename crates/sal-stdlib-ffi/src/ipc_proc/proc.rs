//! `stdlib::proc`: argv buffers and the linear SAL record `ChildProcess`.

use crate::ffi_helpers::{Backoff, deadline_after, io_status, read_name};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, ERR_TIMEOUT, HandleTable, ListTable};
use crate::rt_bridge::read_sal_str;
use std::io::{self, ErrorKind};
use std::os::unix::process::ExitStatusExt;
use std::process::{Child, ChildStderr, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// Most arguments one argv buffer accepts.
pub const PROC_MAX_ARGS: usize = 1 << 16;

/// A child process and its exit code once reaped.
pub(crate) struct ProcChild {
    child: Child,
    code: Option<i64>,
}

/// The SAL exit code of `status`: the exit status, or `128 + signal` for a signal death (shell
/// convention), `-1` if neither is known.
fn proc_exit_code(status: ExitStatus) -> i64 {
    status.code().map_or_else(|| status.signal().map_or(-1, |sig| 128 + i64::from(sig)), i64::from)
}

impl ProcChild {
    /// Wraps a freshly spawned child.
    pub(crate) const fn new(child: Child) -> Self {
        Self { child, code: None }
    }

    /// Takes the child's stdin, stdout and stderr pipes (each `None` unless it was piped).
    pub(crate) fn take_pipes(&mut self) -> (Option<ChildStdin>, Option<ChildStdout>, Option<ChildStderr>) {
        (self.child.stdin.take(), self.child.stdout.take(), self.child.stderr.take())
    }

    // @sace-calls proc_exit_code
    /// Reaps without blocking: the exit code once the child has exited, `None` while it runs.
    pub(crate) fn poll(&mut self) -> io::Result<Option<i64>> {
        if self.code.is_none() {
            self.code = self.child.try_wait()?.map(proc_exit_code);
        }
        Ok(self.code)
    }

    // @sace-calls poll
    // @sace-calls proc_exit_code
    /// Kills the child if it still runs, then reaps it; its exit code.
    pub(crate) fn kill_reap(&mut self) -> io::Result<i64> {
        if let Some(code) = self.poll()? {
            return Ok(code);
        }
        match self.child.kill() {
            Err(err) if err.kind() != ErrorKind::InvalidInput => return Err(err),
            _ => {}
        }
        let code = proc_exit_code(self.child.wait()?);
        self.code = Some(code);
        Ok(code)
    }
}

impl Drop for ProcChild {
    // @sace-calls kill_reap
    /// Never leaves a zombie: kill and reap whatever still runs.
    fn drop(&mut self) {
        let _ = self.kill_reap();
    }
}

static CHILDREN: HandleTable<Arc<Mutex<ProcChild>>> = HandleTable::new();
static ARGS: ListTable<String> = ListTable::new(PROC_MAX_ARGS);

/// The child behind `entry`, recovering from a poisoned lock (the state stays consistent).
fn proc_lock(entry: &Mutex<ProcChild>) -> MutexGuard<'_, ProcChild> {
    entry.lock().unwrap_or_else(PoisonError::into_inner)
}

/// A new, empty argv buffer; `0` once every handle has been handed out.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_args_new() -> i64 {
    ARGS.create()
}

/// Appends the SAL `String` `arg` (no NUL bytes) to argv buffer `args`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_args_push(args: i64, arg: i64) -> i32 {
    let Some(arg) = read_sal_str(arg).filter(|a| !a.contains('\0')) else { return ERR_INVALID_ARG };
    ARGS.push(args, arg)
}

/// Frees argv buffer `args`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_args_free(args: i64) -> i32 {
    ARGS.free(args)
}

// @sace-calls read_name
/// A `Command` for the SAL `String` `program` (looked up on `PATH` unless it has a `/`) with the
/// arguments of argv buffer `args` (`0`: none).
pub(crate) fn proc_command(program: i64, args: i64) -> Result<Command, i32> {
    let program = read_name(program).ok_or(ERR_INVALID_ARG)?;
    let words = ARGS.snapshot(args)?;
    let mut cmd = Command::new(program);
    cmd.args(words);
    Ok(cmd)
}

// @sace-calls proc_command
// @sace-calls new
// @sace-calls io_status
/// Starts `program` with argv buffer `args` (the buffer stays owned by the caller) and all
/// three standard streams on `/dev/null`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_spawn(program: i64, args: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let mut cmd = match proc_command(program, args) {
        Ok(cmd) => cmd,
        Err(code) => return code,
    };
    cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    match cmd.spawn() {
        Ok(child) => CHILDREN.insert_out(Arc::new(Mutex::new(ProcChild::new(child))), slot),
        Err(err) => io_status(&err),
    }
}

// @sace-calls proc_lock
// @sace-calls poll
// @sace-calls io_status
/// Reaps `child` if it has exited: `ERR_OK` with its exit code, `ERR_TIMEOUT` while it runs.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_try_wait(child: i64, out_code: Option<&mut i64>) -> i32 {
    let Some(slot) = out_code else { return ERR_INVALID_ARG };
    let Some(entry) = CHILDREN.with(child, Arc::clone) else { return ERR_INVALID_HANDLE };
    let polled = proc_lock(&entry).poll();
    match polled {
        Ok(Some(code)) => {
            *slot = code;
            ERR_OK
        }
        Ok(None) => ERR_TIMEOUT,
        Err(err) => io_status(&err),
    }
}

// @sace-calls proc_lock
// @sace-calls poll
// @sace-calls deadline_after
// @sace-calls pause
// @sace-calls io_status
/// Waits for `child` to exit and reaps it, at most `timeout_ms` (`<= 0`: until it exits);
/// `ERR_TIMEOUT` (child still running) when the deadline passes first.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_wait(child: i64, timeout_ms: i64, out_code: Option<&mut i64>) -> i32 {
    let Some(slot) = out_code else { return ERR_INVALID_ARG };
    let Some(entry) = CHILDREN.with(child, Arc::clone) else { return ERR_INVALID_HANDLE };
    let deadline = deadline_after(timeout_ms);
    let mut backoff = Backoff::new();
    loop {
        let polled = proc_lock(&entry).poll();
        match polled {
            Ok(Some(code)) => {
                *slot = code;
                return ERR_OK;
            }
            Ok(None) => {}
            Err(err) => return io_status(&err),
        }
        if !backoff.pause(deadline) {
            return ERR_TIMEOUT;
        }
    }
}

// @sace-calls proc_lock
// @sace-calls kill_reap
// @sace-calls io_status
/// Kills `child` (`SIGKILL`) if it still runs and reaps it; a no-op once it has exited. The
/// handle stays live (its exit code is still readable) until `close`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_kill(child: i64) -> i32 {
    let Some(entry) = CHILDREN.with(child, Arc::clone) else { return ERR_INVALID_HANDLE };
    let reaped = proc_lock(&entry).kill_reap();
    match reaped {
        Ok(_) => ERR_OK,
        Err(err) => io_status(&err),
    }
}

// @sace-calls proc_lock
// @sace-calls kill_reap
// @sace-calls io_status
/// Releases `child`, killing and reaping it first if it still runs.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_close(child: i64) -> i32 {
    let Some(entry) = CHILDREN.remove(child) else { return ERR_INVALID_HANDLE };
    let reaped = proc_lock(&entry).kill_reap();
    match reaped {
        Ok(_) => ERR_OK,
        Err(err) => io_status(&err),
    }
}

// @sace-calls capture_count
/// Live child, argv-buffer and capture handles (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_proc_open_count() -> i64 {
    CHILDREN.live_count().saturating_add(ARGS.live_count()).saturating_add(super::capture::capture_count())
}
