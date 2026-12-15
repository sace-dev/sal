//! SAL 1.1.5 Wave 0A gate: the `Bytes` foundation of the standard library.
//!
//! * `bytesFromString`, `bytesToString`, `bytesSlice` and `bytesAppend` give the same results on
//!   the in-process JIT, the Cranelift AOT object and LLVM -O3 (`sal build [--release]` linked
//!   with a C driver), `bytesAppend(b, b)` included; `bytesToString` of invalid UTF-8 traps
//!   `cast out of range`, an out-of-range `bytesSlice` traps `index out of bounds`, and
//!   10k-iteration loops leave zero live runtime allocations and no growing `String` table.
//! * A `read` `Bytes` parameter stays immutable: `bytesAppend` may read it, never append to it.
//! * FFI-STD: `extern function sal_std_*` is reserved outside `namespace stdlib.*`; inside it the
//!   extern declares semantic effects (no `ffi`), passes `String` / `Bytes`, and takes a
//!   `Secret<Bytes>` only without a secret-sink effect (`stdlib.crypto` yes, `stdlib.log` /
//!   `stdlib.fs` no). P0-1: each `sal_std_<subsystem>_*` name is pinned to its namespace and
//!   mandatory effects, only `sal_std_crypto_*` carries `Secret<T>`, and `sal check` / `sal run`
//!   reject Auditor 1's forged `leakKey` extern from a user file and from a `--stdlib` tree.
//! * `register_extra_jit_symbols` links `sal_std_*` externs into the JIT: their `Bytes` /
//!   `String` / `Secret<Bytes>` results (bare or inside a `Result`) are fresh and released at
//!   scope exit, also when the argument is a caller's parameter.

use sal_codegen::jit::{compile_module_native, extra_jit_symbols, register_extra_jit_symbols};
use sal_codegen::runtime::{reset_runtime_state, sal_rt_bytes_drop, sal_rt_bytes_from_str, sal_rt_bytes_len, sal_rt_bytes_new};
use sal_codegen::runtime::{sal_rt_bytes_push, sal_rt_bytes_slice, sal_rt_bytes_to_str, sal_rt_live_allocations, sal_rt_live_strings, sal_rt_str_len};
use std::fmt::Write as _;
use std::fs;
use common::{build_and_link_c, cc_available};
use std::process::Command;
use std::sync::{Mutex, PoisonError};

#[path = "s115_bytes_ffi_foundation/checker.rs"]
mod checker;

static RT_LOCK: Mutex<()> = Mutex::new(());

const BYTES_SAL: &str = r#"
function roundTrip(n: Int) returns Int effects [alloc]
  let b = bytesFromString("hello")
  let s = bytesToString(b)
  var r = bytesLength(b) * 100 + stringLength(s)
  if stringEquals(s, "hello")
    r = r + 1000
  end
  return r + n
end

function sliceMid(n: Int) returns Int effects [alloc]
  let b = bytesFromString("abcdef")
  let p = bytesSlice(b, 1, 4)
  return bytesLength(p) * 1000 + (bytesGet(p, 0) as Int) + n
end

function selfAppend(n: Int) returns Int effects [alloc]
  let b = bytesFromString("ab")
  let first = bytesAppend(b, b)
  let second = bytesAppend(b, b)
  return first * 1000 + second * 100 + (bytesGet(b, 7) as Int) + n
end

function appendOther(n: Int) returns Int effects [alloc]
  let a = bytesFromString("ab")
  let c = bytesFromString("cd")
  let len = bytesAppend(a, c)
  let s = bytesToString(a)
  var r = len * 10 + bytesLength(c)
  if stringEquals(s, "abcd")
    r = r + 100
  end
  return r + n
end

function utf8Push(n: Int) returns Int effects [alloc]
  let b = bytesFromString("ok")
  let _ = bytesPush(b, n as UInt8)
  let s = bytesToString(b)
  return stringLength(s)
end

function sliceTo(n: Int) returns Int effects [alloc]
  let b = bytesFromString("abc")
  let p = bytesSlice(b, 1, n)
  return bytesLength(p)
end

function sliceFrom(n: Int) returns Int effects [alloc]
  let b = bytesFromString("abc")
  return bytesLength(bytesSlice(b, n, 2))
end

function bytesLoop(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let b = bytesFromString("payload")
    let head = bytesToString(bytesSlice(b, 0, 3))
    let _ = bytesAppend(b, b)
    total = total + stringLength(head) + bytesLength(b)
  end
  return total
end

function appendLoop(n: Int) returns Int effects [alloc]
  let acc = bytesNew()
  for i in 0..n
    let piece = bytesFromString("xy")
    let _ = bytesAppend(acc, piece)
  end
  return bytesLength(acc)
end
"#;

/// `(function, argument, result or None for a trap, trap name, max live String buffers)`.
type Case = (&'static str, i64, Option<i64>, &'static str, i64);

/// Every literal stays interned (one live `String` each); no dynamic `String` may survive.
const CASES: &[Case] = &[
    ("roundTrip", 0, Some(1505), "", 1), ("sliceMid", 0, Some(3098), "", 1), ("selfAppend", 0, Some(4898), "", 1),
    ("appendOther", 0, Some(142), "", 3), ("utf8Push", 65, Some(3), "", 1), ("utf8Push", 255, None, "cast out of range", 1),
    ("sliceTo", 3, Some(2), "", 1), ("sliceTo", 1, Some(0), "", 1), ("sliceTo", 4, None, "index out of bounds", 1),
    ("sliceTo", 0, None, "index out of bounds", 1), ("sliceFrom", -1, None, "index out of bounds", 1),
    ("sliceFrom", 0, Some(2), "", 1), ("bytesLoop", 10_000, Some(170_000), "", 1), ("appendLoop", 10_000, Some(20_000), "", 1),
];

#[test]
fn jit_runs_bytes_builtins_with_exact_traps_and_no_leaks() {
    let module = sal_core::parse_module(BYTES_SAL).expect("parse");
    sal_core::check_module(&module).expect("check");
    let compiled = compile_module_native(&module).expect("JIT compile");
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    for &(name, arg, want, trap, strings) in CASES {
        reset_runtime_state();
        match (compiled.call_i64(name, &[arg]), want) {
            (Ok(got), Some(w)) => {
                assert_eq!(got, w, "JIT {name}({arg})");
                assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}({arg}) leaked runtime allocations");
                assert!(sal_rt_live_strings() <= strings, "JIT {name}({arg}) keeps {} strings", sal_rt_live_strings());
            }
            (Err(e), None) => assert!(e.to_string().contains(trap), "JIT {name}({arg}): {e}"),
            (got, want) => panic!("JIT {name}({arg}): got {got:?}, want {want:?}"),
        }
    }
    reset_runtime_state();
}

/// `Result<Bytes, Int32>` C ABI: the fresh copy goes through `out`, status `0` (`7` if the copy failed).
extern "C" fn sal_std_crypto_test_echo_bytes(data: i64, out: &mut i64) -> i32 {
    *out = sal_rt_bytes_slice(data, 0, sal_rt_bytes_len(data));
    if *out == 0 { 7 } else { 0 }
}

/// `Result<String, Int32>` C ABI: a fresh copy of `text`, or status `7` for the empty string.
extern "C" fn sal_std_crypto_test_echo_str(text: i64, out: &mut i64) -> i32 {
    if sal_rt_str_len(text) == 0 {
        return 7;
    }
    let bytes = sal_rt_bytes_from_str(text);
    *out = sal_rt_bytes_to_str(bytes);
    let _ = sal_rt_bytes_drop(bytes);
    0
}

/// A fresh one-byte `Secret<Bytes>` buffer.
extern "C" fn sal_std_crypto_test_secret_bytes(seed: i64) -> i64 {
    let key = sal_rt_bytes_new();
    let _ = sal_rt_bytes_push(key, seed & 0xFF);
    key
}

const ECHO_SAL: &str = r#"
namespace stdlib.crypto
  extern function sal_std_crypto_test_echo_bytes(data: Bytes) returns Result<Bytes, Int32> effects [alloc]
  extern function sal_std_crypto_test_echo_str(text: String) returns Result<String, Int32> effects [alloc]
  extern function sal_std_crypto_test_secret_bytes(seed: Int) returns Secret<Bytes> effects [alloc]
end

function echoBytes(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let b = bytesFromString("payload")
    let r = stdlib::crypto::sal_std_crypto_test_echo_bytes(b)
    let got = match r
      case Ok(copy)
        bytesLength(copy)
      case Err(code)
        -1000
    end
    total = total + got
  end
  return total
end

function echoStr(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let s = stringConcat("pay", "load")
    let got = match stdlib::crypto::sal_std_crypto_test_echo_str(s)
      case Ok(copy)
        stringLength(copy)
      case Err(code)
        code as Int
    end
    total = total + got
  end
  return total
end

function echoErr(n: Int) returns Int effects [alloc]
  return match stdlib::crypto::sal_std_crypto_test_echo_str("")
    case Ok(copy)
      stringLength(copy)
    case Err(code)
      (code as Int) + n
  end
end

function echoParam(b: Bytes) returns Int effects [alloc]
  let r = stdlib::crypto::sal_std_crypto_test_echo_bytes(b)
  return match r
    case Ok(copy)
      bytesLength(copy)
    case Err(code)
      -1
  end
end

function echoParamLoop(n: Int) returns Int effects [alloc]
  let b = bytesFromString("abc")
  var total = 0
  for i in 0..n
    total = total + echoParam(b)
  end
  return total
end

function secretLoop(n: Int) returns Int effects [alloc]
  var total = 0
  for i in 0..n
    let k = stdlib::crypto::sal_std_crypto_test_secret_bytes(i)
    let _ = k
    total = total + 1
  end
  return total
end
"#;

// @sace-calls register_extra_jit_symbols
// @sace-calls extra_jit_symbols
// @sace-calls sal_std_crypto_test_echo_bytes
// @sace-calls sal_std_crypto_test_echo_str
// @sace-calls sal_std_crypto_test_secret_bytes
#[test]
fn extra_jit_symbols_link_sal_std_externs_with_scope_exit_release() {
    let module = sal_core::parse_module(ECHO_SAL).expect("parse");
    sal_core::check_module(&module).expect("check");
    let missing = compile_module_native(&module).err().map(|e| e.to_string()).unwrap_or_default();
    let unregistered = extra_jit_symbols().iter().all(|(name, _)| !name.starts_with("sal_std_crypto_test_"));
    assert!(!unregistered || missing.contains("unresolved extern function"), "{missing}");
    let echo_bytes: extern "C" fn(i64, &mut i64) -> i32 = sal_std_crypto_test_echo_bytes;
    let echo_str: extern "C" fn(i64, &mut i64) -> i32 = sal_std_crypto_test_echo_str;
    let secret: extern "C" fn(i64) -> i64 = sal_std_crypto_test_secret_bytes;
    let (bytes_ptr, str_ptr, secret_ptr) = (echo_bytes as *const u8, echo_str as *const u8, secret as *const u8);
    let syms = [("sal_std_crypto_test_echo_bytes", bytes_ptr), ("sal_std_crypto_test_echo_str", str_ptr), ("sal_std_crypto_test_secret_bytes", secret_ptr)];
    let syms = [syms[0], syms[1], syms[2], ("sal_rt_list_new", bytes_ptr), ("puts", bytes_ptr)];
    register_extra_jit_symbols(&syms);
    let registered = extra_jit_symbols();
    assert!(registered.iter().all(|(name, _)| name.starts_with("sal_std_")), "only sal_std_* is kept: {registered:?}");
    for (name, ptr) in &syms[..3] {
        assert!(registered.contains(&(*name, *ptr)), "{name} registered at its address");
    }
    let compiled = compile_module_native(&module).expect("JIT compile with registered sal_std_* externs");
    let _guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    for (name, arg, want, strings) in [
        ("echoBytes", 10_000, 70_000, 1), ("echoStr", 10_000, 70_000, 2), ("echoErr", 3, 10, 1),
        ("echoParamLoop", 10_000, 30_000, 1), ("secretLoop", 10_000, 10_000, 0),
    ] {
        reset_runtime_state();
        assert_eq!(compiled.call_i64(name, &[arg]).ok(), Some(want), "JIT {name}({arg})");
        assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}({arg}) leaked runtime allocations");
        assert!(sal_rt_live_strings() <= strings, "JIT {name}({arg}) keeps {} strings", sal_rt_live_strings());
    }
    reset_runtime_state();
}

/// The returned `Secret<Bytes>` is scrubbed (`Drop`) and then released at its scope exit.
#[test]
fn sal_std_secret_result_is_scrubbed_then_released() {
    use sal_codegen::mir::own_pass::{apply_direct_ownership, insert_scope_releases};
    let module = sal_core::parse_module(ECHO_SAL).expect("parse");
    let mut mir = sal_codegen::mir::lower_module_to_mir(&module, None).expect("lower");
    apply_direct_ownership(&mut mir).expect("direct ownership");
    insert_scope_releases(&mut mir);
    let body = mir.functions.iter().find(|f| f.name == "secretLoop").map(|f| format!("{:?}", f.body)).unwrap_or_default();
    let (drop, release) = (body.find("Drop("), body.rfind("sal_rt_handle_release"));
    assert!(drop.zip(release).is_some_and(|(d, r)| d < r), "scrub Drop then release:\n{body}");
}

/// C driver: `argv[1]` picks a case, `argv[2]` is its argument; prints `result live strings`.
fn harness() -> String {
    let mut c = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         extern int64_t sal_rt_live_allocations(void);\nextern int64_t sal_rt_live_strings(void);\n",
    );
    let (mut arms, mut declared) = (String::new(), Vec::new());
    for (idx, (name, ..)) in CASES.iter().enumerate() {
        if !declared.contains(name) {
            declared.push(name);
            let _ = writeln!(c, "extern int64_t {name}(int64_t);");
        }
        let _ = writeln!(arms, "    case {idx}: r = {name}(n); break;");
    }
    let _ = write!(
        c,
        "int main(int argc, char **argv) {{\n  int64_t r = 0, n = argc > 2 ? atoll(argv[2]) : 0;\n  \
         switch (argc > 1 ? atoi(argv[1]) : -9) {{\n{arms}    default: return 99;\n  }}\n  \
         printf(\"%lld %lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations(), (long long)sal_rt_live_strings());\n  return 0;\n}}\n"
    );
    c
}

// @sace-calls cc_available
// @sace-calls build_and_link_c
#[test]
fn aot_and_llvm_o3_run_bytes_builtins_with_exact_traps_and_no_leaks() {
    if !cc_available() {
        eprintln!("skipping native execution: no C compiler");
        return;
    }
    for (label, release) in [("aot", false), ("o3", true)] {
        let dir = common::TempDir::new(label);
        let src = dir.write("bytes.sal", BYTES_SAL);
        let exe = build_and_link_c(&dir.0, "bytes", &src, &harness(), release);
        for (idx, &(name, arg, want, trap, strings)) in CASES.iter().enumerate() {
            let out = Command::new(&exe).arg(idx.to_string()).arg(arg.to_string()).output().expect("run driver");
            let words: Vec<i64> = String::from_utf8_lossy(&out.stdout).split_whitespace().filter_map(|w| w.parse().ok()).collect();
            if let Some(w) = want {
                assert!(out.status.success(), "{label} {name}({arg}) trapped: {}", String::from_utf8_lossy(&out.stderr));
                assert_eq!(words.get(..2), Some(&[w, 0][..]), "{label} {name}({arg}): [result, live]");
                assert!(words.get(2).is_some_and(|&s| s <= strings), "{label} {name}({arg}) strings: {words:?}");
            } else {
                // Without `-g` a native trap stops the process silently (the JIT test pins its name).
                assert!(!out.status.success() && words.is_empty(), "{label} {name}({arg}) must trap `{trap}`: {words:?}");
            }
        }
    }
}

/// Auditor 1's `leakKey` program: writes a `Secret<Bytes>` to `@TARGET@` through the forged extern.
const LEAK_KEY_FN: &str = "function leakKey() returns Int effects [alloc]
  let mut b = bytesNew()
  bytesPush(b, 42)
  let k = secret(b)
  let r = stdlib::forged::sal_std_fs_write_atomic(\"@TARGET@\", k)
  return r as Int
end
";

// @sace-calls new
// @sace-calls sal_cli
#[test]
fn forged_leak_key_is_rejected_by_sal_check_and_run_inside_and_outside_stdlib() {
    let dir = common::TempDir::new("leakkey");
    let target = dir.0.join("leaked.bin");
    let program = format!("{}{}", checker::LEAK_KEY_DECL, LEAK_KEY_FN.replace("@TARGET@", &target.to_string_lossy()));
    let user = dir.0.join("leak.sal");
    fs::write(&user, &program).expect("write leak.sal");
    let user = user.to_string_lossy().into_owned();
    // A user file: source provenance rejects the forged extern before anything runs.
    for args in [vec!["check", user.as_str()], vec!["run", user.as_str(), "leakKey"]] {
        let (ok, text) = common::sal_status_text(&args);
        assert!(!ok && text.contains("must match an audited standard-library declaration"), "sal {args:?}: {text}");
    }
    // Even inside a `--stdlib` tree the checker's subsystem policy rejects it three ways.
    let std = dir.0.join("std");
    fs::create_dir_all(&std).expect("create std dir");
    let forged = std.join("forged.sal");
    fs::write(&forged, &program).expect("write std/forged.sal");
    let (flag, forged) = (format!("--stdlib={}", std.to_string_lossy()), forged.to_string_lossy().into_owned());
    for args in [vec!["check", flag.as_str()], vec!["run", flag.as_str(), forged.as_str(), "leakKey"]] {
        let (ok, text) = common::sal_status_text(&args);
        assert!(!ok, "sal {args:?}: {text}");
        for want in ["belongs to `namespace stdlib.fs`", "must declare effects [io]", "cannot take `Secret<Bytes>`"] {
            assert!(text.contains(want), "sal {args:?} must report {want}: {text}");
        }
    }
    assert!(!target.exists(), "the forged extern must never write the secret");
}

mod common;
