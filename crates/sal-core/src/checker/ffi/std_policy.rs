//! **FFI-STD-POLICY** (SAL 1.1.5 P0-1): the fail-closed subsystem policy of every `extern function
//! sal_std_*`. The declaration alone never decides what a trusted export may do:
//!
//! * The name selects one audited subsystem of [`SUBSYSTEMS`] (`sal_std_version`, `_time_`,
//!   `_log_`, `_os_`, `_fs_`, `_ipc_`, `_proc_`, `_crypto_compat_`, `_crypto_`, `_http_`,
//!   `_sqlite_`); any other `sal_std_*` name is rejected.
//! * It must be declared in exactly that subsystem's namespace (`sal_std_fs_*` only in
//!   `namespace stdlib.fs`, `sal_std_crypto_compat_*` only in `stdlib.crypto.compat`,
//!   `sal_std_version` only in `stdlib`).
//! * It must declare the subsystem's effects: `io` for `fs` / `os` / `proc` / `sqlite` / `time`,
//!   `log` for `log`, `io` + `net` for `ipc` / `http` (only the in-memory handle helpers
//!   `sal_std_http_headers_*`, `sal_std_http_msg_*` and the `*_open_count` probes need just `io`).
//! * Only `sal_std_crypto_*` / `sal_std_crypto_compat_*` may take or return a `Secret<T>`.

use super::{MAX_FFI_DEPTH, ffi_base};
use crate::ast::{FnSig, TypeExpr};
use crate::checker::{Diagnostic, SymbolTable, diag};

/// How a [`Subsystem`] prefix matches a symbol.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Match {
    /// The symbol is exactly the prefix.
    Exact,
    /// The symbol starts with the prefix and has more after it.
    Prefix,
}

/// One audited `sal_std_*` subsystem: name prefix, home namespace, mandatory effects, and
/// whether its externs may carry `Secret<T>`.
struct Subsystem {
    prefix: &'static str,
    matching: Match,
    namespace: &'static [&'static str],
    effects: &'static [&'static str],
    secrets: bool,
}

const fn sub(prefix: &'static str, matching: Match, namespace: &'static [&'static str], effects: &'static [&'static str], secrets: bool) -> Subsystem {
    Subsystem { prefix, matching, namespace, effects, secrets }
}

const IO: &[&str] = &["io"];
const IO_NET: &[&str] = &["io", "net"];

// @sace-calls sub
/// Every audited subsystem; the first match wins, so specific entries precede their family.
const SUBSYSTEMS: [Subsystem; 15] = [
    sub("sal_std_version", Match::Exact, &["stdlib"], &[], false),
    sub("sal_std_time_", Match::Prefix, &["stdlib", "time"], IO, false),
    sub("sal_std_log_", Match::Prefix, &["stdlib", "log"], &["log"], false),
    sub("sal_std_os_", Match::Prefix, &["stdlib", "os"], IO, false),
    sub("sal_std_fs_", Match::Prefix, &["stdlib", "fs"], IO, false),
    sub("sal_std_ipc_open_count", Match::Exact, &["stdlib", "ipc"], IO, false),
    sub("sal_std_ipc_", Match::Prefix, &["stdlib", "ipc"], IO_NET, false),
    sub("sal_std_proc_", Match::Prefix, &["stdlib", "proc"], IO, false),
    sub("sal_std_crypto_compat_", Match::Prefix, &["stdlib", "crypto", "compat"], &[], true),
    sub("sal_std_crypto_", Match::Prefix, &["stdlib", "crypto"], &[], true),
    sub("sal_std_http_headers_", Match::Prefix, &["stdlib", "http"], IO, false),
    sub("sal_std_http_msg_", Match::Prefix, &["stdlib", "http"], IO, false),
    sub("sal_std_http_open_count", Match::Exact, &["stdlib", "http"], IO, false),
    sub("sal_std_http_", Match::Prefix, &["stdlib", "http"], IO_NET, false),
    sub("sal_std_sqlite_", Match::Prefix, &["stdlib", "sqlite"], IO, false),
];

// @sace-calls sub
/// The audited subsystem `symbol` belongs to, if any.
fn subsystem(symbol: &str) -> Option<&'static Subsystem> {
    SUBSYSTEMS.iter().find(|s| match s.matching {
        Match::Exact => symbol == s.prefix,
        Match::Prefix => symbol.len() > s.prefix.len() && symbol.starts_with(s.prefix),
    })
}

// @sace-calls ffi_base
/// The first `Secret<T>` inside `ty` (itself, or nested in generic arguments / array elements).
fn secret_in<'a>(ty: &'a TypeExpr, table: &'a SymbolTable, depth: usize) -> Option<&'a TypeExpr> {
    if depth > MAX_FFI_DEPTH {
        return Some(ty);
    }
    match ffi_base(ty, table) {
        TypeExpr::Generic { name, .. } if name == "Secret" => Some(ty),
        TypeExpr::Generic { args, .. } => args.iter().find_map(|a| secret_in(a, table, depth + 1)),
        TypeExpr::Array { elem, .. } | TypeExpr::Group(elem) => secret_in(elem, table, depth + 1),
        TypeExpr::Binary { lhs, rhs, .. } => {
            secret_in(lhs, table, depth + 1).or_else(|| secret_in(rhs, table, depth + 1))
        }
        TypeExpr::Named(_) | TypeExpr::Fn { .. } | TypeExpr::IntLit(_) => None,
    }
}

// @sace-calls subsystem
// @sace-calls push_secret_violations
/// Apply FFI-STD-POLICY to `sig` (already inside `namespace stdlib.*`). `None` when the name
/// is no audited subsystem (nothing else is checked); otherwise whether it may carry secrets.
pub(super) fn check_std_policy(sig: &FnSig, symbol: &str, table: &SymbolTable, diags: &mut Vec<Diagnostic>) -> Option<bool> {
    let Some(sub) = subsystem(symbol) else {
        let known: Vec<&str> = SUBSYSTEMS.iter().map(|s| s.prefix).collect();
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function `{}` names no audited standard-library subsystem", sig.name),
            Some(format!("a `sal_std_*` extern must be one of `{}`", known.join("*` / `"))),
        ));
        return None;
    };
    let home = sub.namespace.join(".");
    if sig.namespace.iter().map(String::as_str).ne(sub.namespace.iter().copied()) {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function `{symbol}` belongs to `namespace {home}`, not `namespace {}`", sig.namespace.join(".")),
            Some(format!("`{}*` externs may only be declared inside `namespace {home}`", sub.prefix)),
        ));
    }
    let missing: Vec<&str> = sub.effects.iter().copied().filter(|e| !sig.effects.effects.contains(*e)).collect();
    if !missing.is_empty() {
        diags.push(diag(
            &sig.name,
            sig.span,
            format!("extern function `{symbol}` must declare effects [{}] (mandatory for `{}*`)", sub.effects.join(", "), sub.prefix),
            Some(format!("add the missing effect(s) {}: a `namespace {home}` extern cannot hide them", missing.join(", "))),
        ));
    }
    if !sub.secrets {
        push_secret_violations(sig, table, diags);
    }
    Some(sub.secrets)
}

// @sace-calls secret_in
/// Every `Secret<T>` parameter or result of a non-crypto `sal_std_*` extern is an error.
fn push_secret_violations(sig: &FnSig, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let hint = || Some("only `stdlib.crypto` externs (`sal_std_crypto_*`) may take or return a `Secret<T>`".to_string());
    for p in &sig.params {
        if let Some(found) = secret_in(&p.ty, table, 0) {
            let msg = format!("information-flow violation: extern function `{}` is not a crypto extern and cannot take `{found}`", sig.name);
            diags.push(diag(&sig.name, p.span, msg, hint()));
        }
    }
    if let Some(found) = secret_in(&sig.ret, table, 0) {
        let msg = format!("information-flow violation: extern function `{}` is not a crypto extern and cannot return `{found}`", sig.name);
        diags.push(diag(&sig.name, sig.span, msg, hint()));
    }
}

#[cfg(test)]
mod tests {
    use crate::{check_module, parse_module};

    /// The checker's messages for `src` (a parse failure is one message).
    fn policy_errors(src: &str) -> Vec<String> {
        let Ok(module) = parse_module(src) else { return vec![format!("parse error in {src}")] };
        check_module(&module).err().map(|e| e.diagnostics.into_iter().map(|d| d.message).collect()).unwrap_or_default()
    }

    fn decl(ns: &str, sig: &str) -> String {
        format!("namespace {ns}\n  extern function {sig}\nend\n")
    }

    // @sace-calls policy_errors
    // @sace-calls decl
    /// Auditor 1's `leakKey` repro: three independent errors, before any caller exists.
    #[test]
    fn forged_namespace_fs_write_with_secret_fails_three_ways() {
        let src = decl("stdlib.forged", "sal_std_fs_write_atomic(path: String, data: Secret<Bytes>) returns Int32 effects [alloc]");
        let errs = policy_errors(&src);
        assert_eq!(errs.len(), 3, "{errs:?}");
        assert!(errs[0].contains("belongs to `namespace stdlib.fs`, not `namespace stdlib.forged`"), "{errs:?}");
        assert!(errs[1].contains("must declare effects [io]"), "{errs:?}");
        assert!(errs[2].starts_with("information-flow violation") && errs[2].contains("cannot take `Secret<Bytes>`"), "{errs:?}");
    }

    // @sace-calls policy_errors
    // @sace-calls decl
    #[test]
    fn subsystem_effects_namespaces_and_secrets_are_mandatory() {
        for (ns, sig, want) in [
            ("stdlib.fs", "sal_std_fs_write_atomic(path: String, data: Bytes) returns Int32 effects [alloc]", "must declare effects [io]"),
            ("stdlib.fs", "sal_std_fs_write_atomic(path: String, data: Secret<Bytes>) returns Int32 effects [io]", "cannot take `Secret<Bytes>`"),
            ("stdlib.crypto", "sal_std_fs_write_atomic(path: String, data: Bytes) returns Int32 effects [io]", "belongs to `namespace stdlib.fs`"),
            ("stdlib.http", "sal_std_http_request(url: String) returns Int32 effects [io]", "must declare effects [io, net]"),
            ("stdlib.http", "sal_std_http_request(url: String) returns Int32 effects [net]", "must declare effects [io, net]"),
            ("stdlib.ipc", "sal_std_ipc_unix_write(stream: Int64, data: Bytes) returns Int32 effects [io]", "must declare effects [io, net]"),
            ("stdlib.log", "sal_std_log_write(level: Int, line: StrSlice) returns Int effects [io]", "must declare effects [log]"),
            ("stdlib.os", "sal_std_os_env_get(name: String) returns Result<Secret<Bytes>, Int32> effects [alloc, io]", "cannot return `Secret<Bytes>`"),
            ("stdlib.time", "sal_std_time_unix_ms() returns Int64 effects none", "must declare effects [io]"),
            ("stdlib.crypto", "sal_std_crypto_compat_sha256(data: Bytes) returns Int32 effects [alloc]", "belongs to `namespace stdlib.crypto.compat`"),
            ("stdlib.crypto.compat", "sal_std_crypto_sha3_256(data: Bytes) returns Int32 effects [alloc]", "belongs to `namespace stdlib.crypto`"),
            ("stdlib.log", "sal_std_version() returns Int64", "belongs to `namespace stdlib`"),
            ("stdlib.test", "sal_std_test_echo(data: Bytes) returns Int32 effects [alloc]", "names no audited standard-library subsystem"),
            ("stdlib.forged", "sal_std_forged_leak(k: Secret<Bytes>) returns Int32 effects [alloc]", "names no audited standard-library subsystem"),
            ("stdlib.fs", "sal_std_fs_(path: String) returns Int32 effects [io]", "names no audited standard-library subsystem"),
        ] {
            let errs = policy_errors(&decl(ns, sig));
            assert!(errs.iter().any(|e| e.contains(want)), "{ns} {sig}: {errs:?}");
        }
    }

    // @sace-calls policy_errors
    // @sace-calls decl
    #[test]
    fn audited_shapes_are_accepted() {
        for (ns, sig) in [
            ("stdlib", "sal_std_version() returns Int64 effects [ffi]"),
            ("stdlib.fs", "sal_std_fs_read_bytes(path: String) returns Result<Bytes, Int32> effects [alloc, io]"),
            ("stdlib.http", "sal_std_http_request(url: String) returns Result<Int64, Int32> effects [io, net]"),
            ("stdlib.http", "sal_std_http_headers_new() returns Int64 effects [io]"),
            ("stdlib.http", "sal_std_http_msg_close(msg: Int64) returns Int32 effects [io]"),
            ("stdlib.ipc", "sal_std_ipc_open_count() returns Int64 effects [io]"),
            ("stdlib.log", "sal_std_log_write(level: Int, line: StrSlice) returns Int effects [log]"),
            ("stdlib.crypto", "sal_std_crypto_secret_eq(a: Secret<Bytes>, b: Secret<Bytes>) returns Int effects [alloc]"),
            ("stdlib.crypto.compat", "sal_std_crypto_compat_p256_keygen(policy: Int) returns Result<Secret<Bytes>, Int32> effects [alloc]"),
        ] {
            assert_eq!(policy_errors(&decl(ns, sig)), Vec::<String>::new(), "{ns} {sig}");
        }
    }
}
