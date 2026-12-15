//! Checker half of the SAL 1.1.5 Wave 0A gate: `read` `Bytes` immutability under `bytesAppend`
//! and the FFI-STD rules of `extern function sal_std_*` (reserved outside `namespace stdlib.*`;
//! semantic effects, `String` / `Bytes` handles and sink-free `Secret<Bytes>` inside it).

/// The checker's error messages for `src` (empty when it checks).
fn check(src: &str) -> Vec<String> {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    match sal_core::check_module(&module) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

// @sace-calls check
#[test]
fn read_bytes_parameter_is_never_appended_to() {
    for bad in [
        "function bad(b: Bytes) returns Int effects [alloc]\n  return bytesAppend(b, b)\nend\n",
        "function bad(b: Bytes) returns Int effects [alloc]\n  let alias = b\n  let other = bytesNew()\n  return bytesAppend(alias, other)\nend\n",
    ] {
        let errs = check(bad);
        assert!(errs.iter().any(|e| e.contains("read-only")), "{bad}: {errs:?}");
    }
    let ok = "function ok(src: Bytes) returns Int effects [alloc]\n  let d = bytesNew()\n  let _ = bytesAppend(d, src)\n  return bytesAppend(d, d)\nend\n";
    assert_eq!(check(ok), Vec::<String>::new());
}

// @sace-calls check
#[test]
fn sal_std_externs_are_reserved_outside_namespace_stdlib() {
    let reserved = "extern function names starting with `sal_std_` are reserved for the SAL standard library";
    for src in [
        "extern function sal_std_evil(x: Int) returns Int effects [ffi]\n",
        "extern function sal_std_fs_read(path: String) returns Bytes effects [io, alloc]\n",
        "namespace app\n  extern function sal_std_evil(x: Int) returns Int effects [ffi]\nend\n",
        "namespace app.stdlib\n  extern function sal_std_evil(k: Secret<Bytes>) returns Int effects [alloc]\nend\n",
    ] {
        let errs = check(src);
        assert!(errs.iter().any(|e| e.starts_with(reserved)), "{src}: {errs:?}");
    }
    // FFI-1 is untouched for every other foreign extern.
    let errs = check("extern function host(s: String) returns Bytes effects [alloc]\n");
    assert!(errs.iter().any(|e| e.contains("must declare effects [ffi]")), "{errs:?}");
    assert!(errs.iter().any(|e| e.contains("type `String` is not C-ABI safe")), "{errs:?}");
}

const STDLIB_DECLS: &str = "\
namespace stdlib.crypto
  extern function sal_std_crypto_digest(data: Secret<Bytes>) returns Bytes effects [alloc]
  extern function sal_std_crypto_derive(seed: Secret<Array<UInt8, 32>>, n: Int32) returns Result<Secret<Bytes>, Int32> effects [alloc]
end
namespace stdlib.fs
  extern function sal_std_fs_read(path: String) returns Result<Bytes, Int32> effects [io, alloc]
  extern function sal_std_fs_write(path: String, data: Bytes) returns Result<Int64, Int32> effects [io]
end
namespace stdlib.log
  extern function sal_std_log_info(msg: String) returns Unit effects [log]
  extern function sal_std_log_raw(data: Bytes) returns Unit effects [log]
end
namespace stdlib.crypto
  extern function sal_std_crypto_upper(text: String) returns Option<String> effects [alloc]
  extern function sal_std_crypto_count(text: String) returns Int
end
";

// @sace-calls check
#[test]
fn sal_std_externs_declare_semantic_effects_inside_stdlib() {
    let digest = "function digest(k: Secret<Bytes>) returns Bytes effects [alloc]\n  return stdlib::crypto::sal_std_crypto_digest(k)\nend\n";
    let read = "function load(p: String) returns Int effects [io, alloc]\n  return match stdlib::fs::sal_std_fs_read(p)\n    case Ok(b)\n      bytesLength(b)\n    case Err(code)\n      code as Int\n  end\nend\n";
    assert_eq!(check(&format!("{STDLIB_DECLS}{digest}{read}")), Vec::<String>::new());
    // The sink effects of `stdlib.log` / `stdlib.fs` still bar secrets at every call site.
    for (callee, effects) in [("stdlib::log::sal_std_log_raw(k)", "[log]"), ("stdlib::fs::sal_std_fs_write(\"f\", k)", "[io]")] {
        let src = format!("{STDLIB_DECLS}function leak(k: Secret<Bytes>) returns Unit effects {effects}\n  let _ = {callee}\nend\n");
        let errs = check(&src);
        assert!(errs.iter().any(|e| e.contains("information-flow violation")), "{callee}: {errs:?}");
    }
    let bad = [
        ("namespace stdlib.log\n  extern function sal_std_log_k(k: Secret<Bytes>) returns Unit effects [log]\nend\n", "information-flow violation"),
        ("namespace stdlib.fs\n  extern function sal_std_fs_k(k: Secret<Bytes>) returns Unit effects [io]\nend\n", "information-flow violation"),
        ("namespace stdlib.fs\n  extern function sal_std_fs_k(edit b: Bytes) returns Unit effects [io]\nend\n", "type `Bytes` is not C-ABI safe"),
        ("namespace stdlib.fs\n  extern function sal_std_fs_k(xs: List<Int>) returns Unit effects [io]\nend\n", "type `List<Int>` is not C-ABI safe"),
        ("namespace stdlib.fs\n  extern function sal_std_fs_k() returns Secret<String> effects [io]\nend\n", "type `Secret<String>` is not C-ABI safe"),
        ("namespace stdlib.fs\n  extern function sal_std_fs_k() returns Result<Bytes, UInt8> effects [io]\nend\n", "cannot hold its C `int32_t` status"),
    ];
    for (src, want) in bad {
        let errs = check(src);
        assert!(errs.iter().any(|e| e.contains(want)), "{src}: {errs:?}");
    }
}

/// Auditor 1's P0-1 `leakKey` declaration: a `sal_std_fs_*` export forged into another namespace
/// with no `io` effect and a raw `Secret<Bytes>`.
pub const LEAK_KEY_DECL: &str =
    "namespace stdlib.forged\n  extern function sal_std_fs_write_atomic(path: String, data: Secret<Bytes>) returns Int32 effects [alloc]\nend\n";

// @sace-calls check
#[test]
fn forged_leak_key_extern_fails_three_independent_policy_rules() {
    let errs = check(LEAK_KEY_DECL);
    assert_eq!(errs.len(), 3, "{errs:?}");
    for want in ["belongs to `namespace stdlib.fs`, not `namespace stdlib.forged`", "must declare effects [io]", "cannot take `Secret<Bytes>`"] {
        assert!(errs.iter().any(|e| e.contains(want)), "{want}: {errs:?}");
    }
}

// @sace-calls check
#[test]
fn subsystem_effects_and_crypto_only_secrets_are_mandatory_inside_stdlib() {
    let decl = |ns: &str, sig: &str| format!("namespace {ns}\n  extern function {sig}\nend\n");
    for (ns, sig, want) in [
        ("stdlib.fs", "sal_std_fs_write_atomic(path: String, data: Bytes) returns Int32 effects [alloc]", "must declare effects [io]"),
        ("stdlib.fs", "sal_std_fs_write_atomic(path: String, data: Secret<Bytes>) returns Int32 effects [io]", "cannot take `Secret<Bytes>`"),
        ("stdlib.crypto", "sal_std_fs_write_atomic(path: String, data: Secret<Bytes>) returns Int32 effects [io]", "belongs to `namespace stdlib.fs`"),
        ("stdlib.http", "sal_std_http_request(url: String) returns Result<Int64, Int32> effects [io]", "must declare effects [io, net]"),
        ("stdlib.http", "sal_std_http_request(url: String) returns Result<Int64, Int32> effects [alloc]", "must declare effects [io, net]"),
        ("stdlib.log", "sal_std_log_write(level: Int, line: StrSlice) returns Int effects [io]", "must declare effects [log]"),
        ("stdlib.log", "sal_std_log_write(level: Int, line: StrSlice) returns Int", "must declare effects [log]"),
        ("stdlib.test", "sal_std_test_echo(data: Bytes) returns Int32 effects [alloc]", "names no audited standard-library subsystem"),
    ] {
        let errs = check(&decl(ns, sig));
        assert!(errs.iter().any(|e| e.contains(want)), "{ns} {sig}: {errs:?}");
    }
}
