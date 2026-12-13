//! Non-`edit` aggregate parameters are passed zero-copy as `ptr noalias readonly nocapture
//! nonnull dereferenceable(N)`: the caller hands over its own storage (no staging alloca and
//! `memcpy`), and LLVM may keep loads of it in registers across the callee's stores. MVS makes
//! that sound, and the negative case pins it: a callee that mutates its own `var` copy copies
//! first, so the caller's value is never written through the shared pointer.

mod common;

use common::{TempDir, check_sal, lock_and_reset};
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, emit_module_llvm_ir};
use std::fs;
use std::process::Command;

const PARAMS_SAL: &str = "\
record Big\n  a: Array<Int, 16>\n  n: Int\nend\n\
function peek(b: Big, i: Int) returns Int\n  requires i >= 0 and i < 16\n  return arrayGet(b.a, i) + b.n\nend\n\
function shadow(b: Big) returns Int\n  var c = b\n  arraySet(edit c.a, 0, 99)\n  c.n = 5\n  return arrayGet(c.a, 0) + c.n + arrayGet(b.a, 0) + b.n\nend\n\
function driver(x: Int) returns Int\n  requires x >= 0 and x < 1000\n  let big = Big(a: [x; 16], n: 1)\n  let r = shadow(big)\n  return r * 100000 + arrayGet(big.a, 0) * 100 + big.n * 10 + peek(big, 3)\nend\n";

fn want(x: i64) -> i64 {
    (99 + 5 + x + 1) * 100_000 + x * 100 + 10 + (x + 1)
}

fn fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    ir.split("\ndefine ").find(|d| d.lines().next().is_some_and(|l| l.contains(&head))).unwrap_or_default()
}

#[test]
fn read_aggregates_pass_zero_copy_and_callee_copies_stay_private() {
    let module = check_sal(PARAMS_SAL);
    let ir = emit_module_llvm_ir(&module, None).expect("emit PARAMS_SAL");
    for name in ["peek", "shadow"] {
        let sig = fn_ir(&ir, name).lines().next().unwrap_or_default();
        assert!(sig.contains("ptr noalias readonly nocapture nonnull dereferenceable(136)"), "{name}:\n{sig}");
    }
    // The caller passes `big` itself: no 136-byte staging copy before either call.
    let driver = fn_ir(&ir, "driver");
    assert!(!driver.contains("i64 136, i1 false"), "read argument copied by the caller:\n{driver}");
    // The callee's `var c = b` is the only copy, and it is what `arraySet` / `c.n =` write.
    let shadow = fn_ir(&ir, ".sal.body.shadow");
    assert_eq!(shadow.matches("i64 136, i1 false").count(), 1, "exactly one private copy:\n{shadow}");
    let jit = compile_module_native(&module).expect("JIT");
    for x in [0_i64, 7, 999] {
        let _guard = lock_and_reset();
        assert_eq!(jit.call_i64("driver", &[x]).expect("JIT driver"), want(x), "JIT driver({x})");
    }
    if find_clang().is_none() {
        eprintln!("skipping native readonly-param check: no clang");
        return;
    }
    let dir = TempDir::new("llvm_readonly_params");
    let host = dir.path().join("host.c");
    fs::write(&host, "#include <stdint.h>\n#include <stdio.h>\nextern int64_t driver(int64_t);\n\
int main(void) { printf(\"%lld %lld %lld\\n\", (long long)driver(0), (long long)driver(7), (long long)driver(999)); return 0; }\n")
        .expect("write host");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM object");
        let (obj, exe) = (dir.path().join(format!("p_{opt:?}.o")), dir.path().join(format!("p_{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        assert!(Command::new("cc").arg(&host).arg(&obj).arg("-o").arg(&exe).status().expect("cc").success(), "link {opt:?}");
        let out = Command::new(&exe).output().expect("run");
        let expect = format!("{} {} {}", want(0), want(7), want(999));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), expect, "native {opt:?}");
    }
}

#[test]
fn read_aggregate_params_cannot_be_written_through() {
    for body in ["  b.n = 5\n  return 0\n", "  arraySet(edit b.a, 0, 1)\n  return 0\n"] {
        let src = format!("record Big\n  a: Array<Int, 16>\n  n: Int\nend\nfunction bad(b: Big) returns Int\n{body}end\n");
        let module = sal_core::parse_module(&src).expect("parse");
        let err = format!("{:?}", sal_core::check_module(&module).expect_err(&src));
        assert!(err.contains("immutable") || err.contains("read"), "{src}: {err}");
    }
}
