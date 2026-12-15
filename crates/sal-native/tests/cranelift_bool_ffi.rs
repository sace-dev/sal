//! Cranelift JIT / AOT `Bool` values at the FFI boundary are canonicalized with `!= 0`.
//!
//! SAL keeps every `Bool` as `0` / `1` inside a function (`not b` is `b ^ 1`, `b == true`
//! compares words, a `Bool` byte store truncates), so a C caller or extern handing over `2` or
//! `256` for `true` must be normalized where it enters: exported parameters, extern results
//! and `edit Bool` places an extern wrote. The LLVM backend does the same
//! (`llvm_redteam::p2_3_non_canonical_bool_words_from_c_read_as_true`).

mod common;

use common::{TempDir, check_sal, lock_and_reset};
use sal_native::{compile_module_native, compile_module_object};
use std::fs;
use std::process::Command;

const BOOL_SAL: &str = "\
function boolMatch(b: Bool) returns Int\n  match b\n    case true\n      return 7\n    case false\n      return 3\n  end\nend\n\
function boolNot(b: Bool) returns Int\n  if not b\n    return 1\n  end\n  return 0\nend\n\
function boolEq(b: Bool) returns Int\n  if b == true\n    return 1\n  end\n  return 0\nend\n\
function boolStore(b: Bool) returns Int\n  var flags = [false; 4]\n  arraySet(edit flags, 2, b)\n  if arrayGet(flags, 2)\n    return 1\n  end\n  return 0\nend\n";

const EXTERN_SAL: &str = "\
extern function c_raw_bool(x: Int) returns Bool effects [ffi]\n\
extern function c_raw_set(edit b: Bool, x: Int) effects [ffi]\n\
function viaExtern(x: Int) returns Int effects [ffi]\n  if not c_raw_bool(x)\n    return 3\n  end\n  return 7\nend\n\
function viaEdit(x: Int) returns Int effects [ffi]\n  var b = false\n  c_raw_set(edit b, x)\n  if b == true\n    return 7\n  end\n  return 3\nend\n";

/// `(true word, expected)` per function: `0` is false, `1` / `2` / `256` are all `true`.
fn expected(name: &str, word: i64) -> i64 {
    let truth = word != 0;
    match (name, truth) {
        ("boolMatch", true) => 7,
        ("boolMatch", false) => 3,
        ("boolNot", t) | ("boolEq", t) => i64::from(if name == "boolNot" { !t } else { t }),
        ("boolStore", t) => i64::from(t),
        _ => -1,
    }
}

#[test]
fn jit_normalizes_non_canonical_bool_parameters() {
    let jit = compile_module_native(&check_sal(BOOL_SAL)).expect("JIT");
    for name in ["boolMatch", "boolNot", "boolEq", "boolStore"] {
        for word in [0_i64, 1, 2, 256, -1] {
            let _guard = lock_and_reset();
            let got = jit.call_i64(name, &[word]).unwrap_or_else(|e| panic!("{name}({word}): {e}"));
            assert_eq!(got, expected(name, word), "JIT {name}({word})");
        }
    }
}

const HOST_C: &str = "\
#include <stdint.h>\n#include <stdio.h>\n\
extern int64_t boolMatch(int64_t);\nextern int64_t boolNot(int64_t);\nextern int64_t boolEq(int64_t);\n\
extern int64_t boolStore(int64_t);\nextern int64_t viaExtern(int64_t);\nextern int64_t viaEdit(int64_t);\n\
int64_t c_raw_bool(int64_t x) { return x; }\n\
void c_raw_set(uint8_t *b, int64_t x) { *b = (uint8_t)x; }\n\
int main(int argc, char **argv) {\n  (void)argv;\n  volatile int64_t in[4] = {0, 1, 2, 256};\n\
  for (int i = 0; i < 4; i++) {\n    int64_t w = in[i] + argc - 1;\n\
    printf(\"%lld %lld %lld %lld %lld\\n\", (long long)boolMatch(w), (long long)boolNot(w),\n\
      (long long)boolEq(w), (long long)boolStore(w), (long long)viaExtern(w));\n  }\n\
  printf(\"%lld %lld\\n\", (long long)viaEdit(0), (long long)viaEdit(2));\n  return 0;\n}\n";

#[test]
fn aot_normalizes_bool_parameters_extern_results_and_extern_edits() {
    if Command::new("cc").arg("--version").output().is_err() {
        eprintln!("skipping Cranelift AOT Bool FFI test: no C compiler");
        return;
    }
    let module = check_sal(&format!("{BOOL_SAL}{EXTERN_SAL}"));
    let art = compile_module_object(&module).expect("Cranelift AOT object");
    let dir = TempDir::new("cranelift_bool_ffi");
    let (sal_obj, host, exe) = (dir.path().join("sal.o"), dir.path().join("host.c"), dir.path().join("bool_ffi"));
    fs::write(&sal_obj, &art.object_bytes).expect("write object");
    fs::write(&host, HOST_C).expect("write host");
    let link = Command::new("cc").arg(&host).arg(&sal_obj).arg("-o").arg(&exe).status().expect("cc");
    assert!(link.success(), "link failed");
    let out = Command::new(&exe).output().expect("run");
    assert!(out.status.success(), "Bool FFI binary crashed: {:?}", out.status);
    let text = String::from_utf8_lossy(&out.stdout);
    // Words 2 and 256 are `true`; viaEdit(2): the extern stored byte 2 into `b`.
    // (A plain `uint8_t` cast of 256 stores 0, so viaEdit only probes 0 and 2.)
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines, ["3 1 0 0 3", "7 0 1 1 7", "7 0 1 1 7", "7 0 1 1 7", "3 7"], "{text}");
}
