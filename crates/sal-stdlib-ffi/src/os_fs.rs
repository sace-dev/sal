//! Hosted `stdlib::os` and `stdlib::fs` FFI exports (SAL 1.1.5 Wave 2B; durable `File` / `Dir` /
//! `StagedWrite` primitives: pre-bootstrap Wave 2A).

pub mod durable;
pub mod durable_ffi;
pub mod flock;
pub mod fs;
pub mod fs_handles;
pub mod os;
pub mod staged;

use crate::JitSymbol;

/// `sal_std_os_*` and `sal_std_fs_*` JIT exports, in name order (names are unique).
#[must_use]
pub(crate) fn os_fs_jit_symbols() -> &'static [JitSymbol] {
    const ALL: &[JitSymbol] = jit_symbols![
        durable_ffi::sal_std_fs_dir_close,
        durable_ffi::sal_std_fs_dir_open,
        durable_ffi::sal_std_fs_dir_sync,
        durable_ffi::sal_std_fs_dir_sync_path,
        fs::sal_std_fs_exists,
        durable_ffi::sal_std_fs_fail_next_dir_sync_for_test,
        durable_ffi::sal_std_fs_file_append_all,
        durable_ffi::sal_std_fs_file_close,
        durable_ffi::sal_std_fs_file_len,
        durable_ffi::sal_std_fs_file_open,
        durable_ffi::sal_std_fs_file_read_exact_at,
        fs::sal_std_fs_file_size,
        durable_ffi::sal_std_fs_file_sync,
        durable_ffi::sal_std_fs_file_truncate,
        durable_ffi::sal_std_fs_file_write_all_at,
        fs::sal_std_fs_is_dir,
        fs::sal_std_fs_is_file,
        flock::sal_std_fs_lock,
        fs::sal_std_fs_mkdir_all,
        durable_ffi::sal_std_fs_open_dir_count,
        durable_ffi::sal_std_fs_open_file_count,
        flock::sal_std_fs_open_lock_count,
        durable_ffi::sal_std_fs_open_staged_count,
        fs::sal_std_fs_open_walk_count,
        fs::sal_std_fs_read_bytes,
        fs::sal_std_fs_read_text,
        fs::sal_std_fs_remove_dir_all,
        fs::sal_std_fs_remove_file,
        durable_ffi::sal_std_fs_reset_dir_sync_failures_for_test,
        durable_ffi::sal_std_fs_stage,
        durable_ffi::sal_std_fs_staged_abort,
        durable_ffi::sal_std_fs_staged_append,
        durable_ffi::sal_std_fs_staged_commit,
        durable_ffi::sal_std_fs_staged_sync,
        durable_ffi::sal_std_fs_staged_write_at,
        fs::sal_std_fs_temp_dir,
        flock::sal_std_fs_unlock,
        fs::sal_std_fs_walk_close,
        fs::sal_std_fs_walk_get,
        fs::sal_std_fs_walk_len,
        fs::sal_std_fs_walk_open,
        fs::sal_std_fs_write_atomic,
        durable_ffi::sal_std_fs_write_atomic_durable,
        fs::sal_std_fs_write_text_atomic,
        os::sal_std_os_arg_at,
        os::sal_std_os_arg_count,
        os::sal_std_os_cwd,
        os::sal_std_os_env_get,
        os::sal_std_os_exit,
        os::sal_std_os_install_shutdown_handler,
        os::sal_std_os_request_shutdown_for_test,
        os::sal_std_os_reset_shutdown_for_test,
        os::sal_std_os_shutdown_requested,
        os::sal_std_os_stderr_write,
        os::sal_std_os_stdin_read_line,
        os::sal_std_os_stdout_write,
    ];
    ALL
}
