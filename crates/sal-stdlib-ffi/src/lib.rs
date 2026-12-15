#![deny(unsafe_op_in_unsafe_fn)]
//! Hosted half of the SAL 1.1.5 standard library (`docs/design/SAL_1_1_5_STDLIB.md`).
//!
//! Pure `stdlib::*` modules are SAL source; what SAL cannot do itself (time, files, processes,
//! sockets, crypto primitives, HTTP/PQ-TLS, `SQLite`) is a `sal_std_*` C-ABI export from this
//! crate, declared in SAL as an `extern function` inside `namespace stdlib`. The crate builds
//! both as an `rlib` (the `sal` JIT registers [`stdlib_jit_symbols`]) and as
//! `libsal_stdlib_ffi.a` (linked with AOT / LLVM objects before `libsal_rt.a`).
//!
//! `unsafe` is confined to `rt_bridge`, narrow POSIX/C-ABI shims, and the `#[unsafe(no_mangle)]`
//! export attributes; [`handles`] and [`ffi_helpers`] are `forbid(unsafe_code)`.

/// Builds a `&'static [JitSymbol]` table from `extern "C" fn` paths without repeating string names.
macro_rules! jit_symbols {
    (@acc [$($out:expr,)*]) => {
        &[$($out),*]
    };
    (@acc [$($out:expr,)*] $mod:ident :: $name:ident $(, $($rest:tt)*)?) => {
        jit_symbols!(@acc [$($out,)* (stringify!($name), $mod::$name as *const u8),] $($($rest)*)?)
    };
    (@acc [$($out:expr,)*] $name:ident $(, $($rest:tt)*)?) => {
        jit_symbols!(@acc [$($out,)* (stringify!($name), $name as *const u8),] $($($rest)*)?)
    };
    ($($body:tt)*) => {
        jit_symbols!(@acc [] $($body)*)
    };
}

pub mod crypto;
pub mod ffi_helpers;
pub mod handles;
pub mod http;
pub mod ipc_proc;
pub mod os_fs;
pub mod rt_bridge;
pub mod sqlite;
pub mod time_log;

use std::sync::OnceLock;

/// One JIT symbol: the exported C name and the address the JIT binds it to.
pub type JitSymbol = (&'static str, *const u8);

/// Immutable static table of code pointers; function addresses are thread-safe to read.
struct SyncSymbols(Vec<JitSymbol>);

// SAFETY: Every pointer in `SyncSymbols` is the immutable code address of an `extern "C" fn`
// exported by this binary, never mutated or dereferenced as mutable memory.
unsafe impl Send for SyncSymbols {}

// SAFETY: Shared immutable access to static function pointers is safe across threads.
unsafe impl Sync for SyncSymbols {}

/// The stdlib FFI ABI version: SAL `1.1.5` as `major * 10_000 + minor * 100 + patch`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_version() -> i64 {
    10105
}

// @sace-calls sal_std_version
// @sace-calls time_log_jit_symbols
// @sace-calls os_fs_jit_symbols
// @sace-calls ipc_proc_jit_symbols
// @sace-calls crypto_jit_symbols
// @sace-calls http_jit_symbols
// @sace-calls sqlite_jit_symbols
/// Collect every `sal_std_*` export from the core and each subsystem in deterministic order.
fn collect_jit_symbols() -> SyncSymbols {
    let mut syms = vec![("sal_std_version", sal_std_version as *const u8)];
    syms.extend_from_slice(time_log::time_log_jit_symbols());
    syms.extend_from_slice(os_fs::os_fs_jit_symbols());
    syms.extend_from_slice(ipc_proc::ipc_proc_jit_symbols());
    syms.extend_from_slice(crypto::crypto_jit_symbols());
    syms.extend_from_slice(http::http_jit_symbols());
    syms.extend_from_slice(sqlite::sqlite_jit_symbols());
    SyncSymbols(syms)
}

// @sace-calls collect_jit_symbols
/// The `sal_std_*` exports of this build as `(name, address)`, for the `sal` JIT's extra symbol
/// registration. Names are unique; the order is stable within a build.
#[must_use]
pub fn stdlib_jit_symbols() -> &'static [JitSymbol] {
    static ALL: OnceLock<SyncSymbols> = OnceLock::new();
    ALL.get_or_init(collect_jit_symbols).0.as_slice()
}
