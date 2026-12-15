//! Hosted `stdlib::os` and `stdlib::fs` FFI exports (SAL 1.1.5 Wave 2B).

pub mod flock;
pub mod fs;
pub mod os;

use crate::JitSymbol;

/// `sal_std_os_*` and `sal_std_fs_*` JIT exports, in name order (names are unique).
#[must_use]
pub(crate) fn os_fs_jit_symbols() -> &'static [JitSymbol] {
    const ALL: &[JitSymbol] = jit_symbols![
        fs::sal_std_fs_exists,
        fs::sal_std_fs_file_size,
        fs::sal_std_fs_is_dir,
        fs::sal_std_fs_is_file,
        flock::sal_std_fs_lock,
        fs::sal_std_fs_mkdir_all,
        flock::sal_std_fs_open_lock_count,
        fs::sal_std_fs_open_walk_count,
        fs::sal_std_fs_read_bytes,
        fs::sal_std_fs_read_text,
        fs::sal_std_fs_remove_dir_all,
        fs::sal_std_fs_remove_file,
        fs::sal_std_fs_temp_dir,
        flock::sal_std_fs_unlock,
        fs::sal_std_fs_walk_close,
        fs::sal_std_fs_walk_get,
        fs::sal_std_fs_walk_len,
        fs::sal_std_fs_walk_open,
        fs::sal_std_fs_write_atomic,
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
