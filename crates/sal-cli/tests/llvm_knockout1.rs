//! Check LLVM lowering and optimized foreign calls at both optimization levels.

#![cfg(unix)]

mod backend_parity;

use backend_parity::{checked, temp_dir};
use sal_codegen::aot::link_c_harness_with_libs;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
use std::process::Command;

fn body<'a>(ir: &'a str, name: &str) -> &'a str {
    let signature = format!("@\"{name}\"(");
    ir.split("define ").find(|f| f.lines().next().is_some_and(|l| l.contains(&signature))).unwrap_or_else(|| panic!("missing {name} in {ir}"))
}

fn exercise(label: &str, source: &str, harness: &str, inspect: fn(&str)) {
    let Some(clang) = find_clang() else { return };
    let module = checked(source);
    let dir = temp_dir(label);
    let input = dir.join("test.ll");
    let obj = dir.join("test.o");
    let exe = dir.join("run");
    let target = Command::new(&clang).arg("-dumpmachine").output().expect("target");
    let triple = String::from_utf8(target.stdout).expect("triple");
    for (opt, flag) in [(LlvmOptLevel::O3, "-O3"), (LlvmOptLevel::Oz, "-Oz")] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..Default::default() }).expect("LLVM");
        inspect(&art.ir);
        std::fs::write(&input, format!("target triple = \"{}\"\n{}", triple.trim(), art.ir)).expect("write IR");
        let output = Command::new(&clang).args([flag, "-Werror", "-Wno-override-module", "-c"]).arg(&input)
            .arg("-o").arg(&obj).output().expect("clang");
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        link_c_harness_with_libs(&obj, &[], &[], harness, &exe).expect("link");
        let status = Command::new(&exe).status().expect("run");
        assert!(status.success(), "{flag} {status}");
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

#[test]
fn wide_pick() {
    let source = "
function leftNewer(a: Option<UInt128>, b: Option<UInt128>) returns Bool
  return isSome(a) and (isNone(b) or unwrapOr(a, 0) > unwrapOr(b, 0))
end
function stampMax(a: Option<UInt128>, b: Option<UInt128>) returns Option<UInt128>
  if leftNewer(a, b)
    return a
  end
  return b
end
function signedPick(go: Bool, x: Int128) returns Option<Int128>
  if go
    return Some(x)
  end
  return None
end
";
    let harness = r"
#include <stdint.h>
typedef struct { uint8_t tag; __uint128_t value; } Opt;
extern int64_t stampMax(Opt*, Opt*, Opt*), signedPick(uint8_t, __int128, Opt*);
int main(void) {
    Opt some = {0}, none = {0};
    signedPick(1, -1, &some);
    signedPick(0, -1, &none);
    if (some.tag == none.tag || some.value != ~(__uint128_t)0 || none.value) return 1;
    none.value = some.value;
    Opt small = {some.tag, 9}, large = {some.tag, ((__uint128_t)1 << 127) + 3};
    Opt values[] = {none, small, large, some};
    for (int i=0; i<4; i++) for (int j=0; j<4; j++) {
        Opt out = none, expected = values[i > j ? i : j];
        stampMax(&values[i], &values[j], &out);
        if (out.tag != expected.tag || out.value != (i || j ? expected.value : 0)) return 2;
    }
    return 0;
}
";
    exercise("wide-pick", source, harness, |ir| {
        for name in [".sal.body.stampMax", "signedPick"] {
            let f = body(ir, name);
            assert_eq!(!f.contains("br i1"), cfg!(target_arch = "x86_64"), "{f}");
            if cfg!(target_arch = "x86_64") {
                assert!(f.matches("select i1").count() >= 2 && f.contains(", i128 "), "{f}");
                assert!(!f.contains("memcpy"), "{f}");
            }
        }
    });
}

#[test]
fn validated_ranges() {
    let source = "
function bits(a: UInt8, b: UInt16, c: UInt32, d: UInt64, e: UInt128) returns Int
  return leadingZeros(a) + trailingZeros(b) + popCount(c) + leadingZeros(d) + trailingZeros(e)
end
function length(edit xs: Slice<Int>) returns Int
  return sliceLength(xs)
end
";
    let harness = r"
#include <stdint.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
typedef struct { int64_t *base, len, list; } View;
extern int64_t length(View*), bits(uint8_t, uint16_t, uint32_t, uint64_t, __uint128_t);
int main(void) {
    int64_t x = 1;
    View v = {&x, 1, 0};
    if (length(&v) != 1 || bits(0,0,UINT32_MAX,0,0) != 248) return 1;
    pid_t pid = fork();
    if (!pid) { v.len = -1; length(&v); _exit(1); }
    int s;
    return pid < 0 || waitpid(pid,&s,0) != pid || !WIFSIGNALED(s) || WTERMSIG(s) != SIGABRT;
}
";
    exercise("validated-ranges", source, harness, |ir| {
        for w in [8, 16, 32, 64, 128] {
            let range = format!("!range !{{i{w} 0, i{w} {}}}", w + 1);
            assert!(body(ir, "bits").lines().any(|l| l.contains("call ") && l.contains(&range)), "{range}");
        }
        let inner = body(ir, ".sal.body.length");
        assert!(inner.lines().any(|l| l.contains("load i64") && l.contains("!range !{i64 0, i64 -9223372036854775808}")), "{inner}");
        assert!(!body(ir, "length").contains("!range"));
    });
}

#[test]
fn guarded_helpers() {
    let source = "
function masked(x: Int) returns Int
  return x & 7
end
function slot(x: UInt64) returns Int
  return (x % 16) as Int
end
function residue(x: Int) returns Int
  let modulus = 5
  return x % (-modulus)
end
function boolCode(b: Bool) returns Int
  if b
    return 1
  end
  return 0
end
function window(n: Int, x: Int, y: UInt64) returns Int
  var acc = 9223372036854774783
  for i in 0..n
    acc = acc + (masked(x) + slot(y) + residue(x) + boolCode(i > 0))
  end
  return acc
end
";
    let harness = r"
#include <stdint.h>
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>
extern int64_t window(int64_t, int64_t, uint64_t);
int main(void) {
    int64_t xs[] = {INT64_MIN, -19, 0, 7, INT64_MAX};
    for (int k=0; k<5; k++) {
        int64_t x = xs[k];
        for (int n=-1; n<=50; n++) {
            int64_t expected = INT64_MAX - 1024;
            for (int i=0; i<n; i++) expected += (x & 7) + 3 + x % 5 + (i > 0);
            if (window(n,x,19) != expected) return 1;
        }
    }
    pid_t pid = fork();
    if (!pid) { alarm(3); window(INT64_MAX,7,UINT64_MAX); _exit(1); }
    int s;
    return pid < 0 || waitpid(pid,&s,0) != pid || !WIFSIGNALED(s) || WTERMSIG(s) != SIGABRT;
}
";
    exercise("guarded-helpers", source, harness, |ir| {
        let f = body(ir, "window");
        let (fast, slow) = f.split_once("\nforchecked").unwrap_or_else(|| panic!("{f}"));
        assert!(fast.contains("forfast") && fast.contains("add nsw i64"), "{fast}");
        assert!(!fast.contains("sadd.with.overflow"), "{fast}");
        assert!(slow.contains("sadd.with.overflow.i64"), "{slow}");
    });
}
