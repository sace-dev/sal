//! Hosted `stdlib::ipc` (Unix-domain stream sockets) and `stdlib::proc` (child processes) FFI
//! exports (SAL 1.1.5 Wave 2C).

pub mod capture;
pub mod ipc;
pub mod proc;

use crate::JitSymbol;

/// Every `stdlib::ipc` / `stdlib::proc` export, as registered with the `sal` JIT.
const IPC_PROC_SYMBOLS: &[JitSymbol] = jit_symbols![
    ipc::sal_std_ipc_unix_bind,
    ipc::sal_std_ipc_unix_accept,
    ipc::sal_std_ipc_unix_listener_close,
    ipc::sal_std_ipc_unix_connect,
    ipc::sal_std_ipc_unix_set_timeout,
    ipc::sal_std_ipc_unix_read,
    ipc::sal_std_ipc_unix_write,
    ipc::sal_std_ipc_unix_shutdown_write,
    ipc::sal_std_ipc_unix_stream_close,
    ipc::sal_std_ipc_open_count,
    proc::sal_std_proc_args_new,
    proc::sal_std_proc_args_push,
    proc::sal_std_proc_args_free,
    proc::sal_std_proc_spawn,
    proc::sal_std_proc_try_wait,
    proc::sal_std_proc_wait,
    proc::sal_std_proc_kill,
    proc::sal_std_proc_close,
    proc::sal_std_proc_open_count,
    capture::sal_std_proc_run_capture,
    capture::sal_std_proc_cap_exit,
    capture::sal_std_proc_cap_stdout,
    capture::sal_std_proc_cap_stderr,
    capture::sal_std_proc_cap_close,
];

/// `sal_std_ipc_*` and `sal_std_proc_*` JIT exports.
#[must_use]
pub(crate) fn ipc_proc_jit_symbols() -> &'static [JitSymbol] {
    IPC_PROC_SYMBOLS
}
