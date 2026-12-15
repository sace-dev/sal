//! C does not enforce SAL's mutable value semantics. Even proved bodies need entry guards.

#![cfg(unix)]

mod backend_parity;

use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Command;

const SOURCE: &str = r"
function ro_get(s: Slice<Int>, i: Int) returns Int
 return sliceGet(s, i)
end

function ro_get_proved(s: Slice<Int>, i: Int) returns Int
 requires 0 <= i and i < sliceLength(s)
 return sliceGet(s, i)
end

function ro_sub00(s: Slice<Int>) returns Int
 return sliceLength(subSlice(s, 0, 0))
end

function ro_empty(s: Slice<Int>, i: Int) returns Int
 return sliceLength(subSlice(s, i, i))
end

function aliasW(edit a: Slice<Int>, edit b: Slice<Int>, edit c: Slice<Int>) returns Unit
 for i in 0..sliceLength(a)
   sliceSet(edit a, i, 7)
 end
 if sliceLength(b) > 0
   sliceSet(edit b, 0, 9)
 end
end

function aliasR(s: Slice<Int>, edit t: Slice<Int>, u: Slice<Int>) returns Unit
 if sliceLength(s) > 0 and sliceLength(t) > 0
   sliceSet(edit t, 0, sliceGet(s, 0))
 end
end

function readOnly(s: Slice<Int>, t: Slice<Int>) returns Bool
 return sliceLength(s) == sliceLength(t)
end

function wide(s: Slice<UInt8>, edit t: Slice<UInt128>) returns Int
 return sliceLength(s)
end

record Entry
 value: Int
 flag: Bool
end

function padded(s: Slice<UInt8>, edit t: Slice<Entry>) returns Int
 return sliceLength(s)
end

function optionSpan(s: Slice<UInt8>, edit t: Slice<Option<UInt64>>) returns Int
 return sliceLength(s)
end
";

const HARNESS: &str = r"
#include <stdint.h>
#include <stdlib.h>
typedef struct { void *base; int64_t len, list; } View;
extern int64_t ro_get(View *, int64_t);
extern int64_t ro_get_proved(View *, int64_t);
extern int64_t ro_sub00(View *);
extern int64_t ro_empty(View *, int64_t);
extern int64_t aliasW(View *, View *, View *);
extern int64_t aliasR(View *, View *, View *);
extern int64_t readOnly(View *, View *);
extern int64_t wide(View *, View *);
extern int64_t padded(View *, View *);
extern int64_t optionSpan(View *, View *);

#ifdef __linux__
#include <sys/prctl.h>
#endif

int main(int argc, char **argv) {
    if (argc != 2) return 2;
#ifdef __linux__
    /* Expected aborts need a signal, not a core dump per case. */
    prctl(PR_SET_DUMPABLE, 0L);
#endif
    _Alignas(16) int64_t x[12] = {0};
    View a = {x, 4, 0}, b = {x+4, 4, 0}, c = {x+8, 4, 0};
    View s = {x, 8, 0}, t = {x, 8, 0};
    View bytes = {(uint8_t *)x + 15, 1, 0}, word = {x, 1, 0};
    switch (atoi(argv[1])) {
    case 0:
        if (ro_sub00(&a) != 0) return 7;
        aliasW(&a, &b, &c);
        if (x[3] != 7 || x[4] != 9) return 3;
        aliasR(&a, &b, &a);
        if (x[4] != 7 || !readOnly(&s, &s)) return 4;
        a.len = 0;
        aliasW(&a, &s, &c);
        a.base = x + 2;
        aliasW(&s, &a, &c);
        a.base = NULL;
        aliasW(&a, &s, &c);
        bytes.base = (uint8_t *)x + 16;
        if (wide(&bytes, &word) != 1 || padded(&bytes, &word) != 1 ||
            optionSpan(&bytes, &word) != 1) return 5;
        return 0;
    case 1: aliasW(&a, &a, &c); break;
    case 2: aliasW(&s, &t, &c); break;
    case 3: b.base = x+2; aliasW(&a, &b, &c); break;
    case 4: aliasR(&s, &t, &c); break;
    case 5: aliasR(&c, &s, &t); break;
    case 6: aliasW(&a, &b, &a); break;
    case 7: wide(&bytes, &word); break;
    case 8: padded(&bytes, &word); break;
    case 9: optionSpan(&bytes, &word); break;
    case 10: c.len = INT64_MAX; aliasW(&a, &b, &c); break;
    case 11: c.base = (void *)(UINTPTR_MAX - 7); aliasW(&a, &b, &c); break;
    case 12: c.len = -1; aliasW(&a, &b, &c); break;
    case 13: c.list = 1; aliasW(&a, &b, &c); break;
    case 14: c.base = NULL; aliasW(&a, &b, &c); break;
    /* The product alone wraps to zero, so addition cannot catch it. */
    case 15: c.len = INT64_C(1) << 61; aliasW(&a, &b, &c); break;
    case 16: a.len = -1; ro_sub00(&a); break;
    case 17: a.base = NULL; a.len = INT64_MIN; ro_sub00(&a); break;
    case 18: a.len = INT64_MAX; ro_empty(&a, INT64_MAX/2); break;
    case 19: a.len = INT64_MAX; ro_get(&a, INT64_MAX/2); break;
    case 20: a.len = INT64_MAX; ro_get(&a, INT64_C(1) << 61); break;
    case 21: a.len = INT64_MAX; ro_get_proved(&a, INT64_MAX/2); break;
    case 22: a.len = INT64_MAX; ro_get_proved(&a, INT64_C(1) << 61); break;
    default: return 6;
    }
    return 1;
}
";

fn run(dir: &Path, program: &Path, args: &[&str]) -> String {
    let out = Command::new(program)
        .current_dir(dir)
        .env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(args)
        .output()
        .expect("run command");
    let log = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "{args:?}\n{log}");
    log
}

// @sace-calls check_entries
#[test]
fn proved_c_entries_reject_overlapping_mutation() {
    if !backend_parity::lean_available() { return; }
    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = backend_parity::temp_dir("slice-entry");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    std::fs::write(dir.join("entry.sal"), SOURCE).expect("source");
    std::fs::write(dir.join("check.c"), HARNESS).expect("harness");
    let report = run(&dir, sal, &[
        "prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "facts", "entry.sal",
    ]);
    assert!(report.contains("PROVED  kernel") && report.contains("SliceBounds in body"), "{report}");
    let ir = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "entry.sal"]);
    assert!(ir.contains("define i64 @\"aliasW\"(ptr %p0, ptr %p1, ptr %p2)"), "{ir}");
    assert!(ir.contains(".sal.body.readOnly"), "{ir}");
    let implementation = ir.split("define internal i64 @\".sal.body.aliasW\"(")
        .nth(1).expect("private body").split("\n}").next().expect("definition");
    assert!(implementation.starts_with("ptr noalias"), "{implementation}");
    assert!(!implementation.contains("with.overflow"), "{implementation}");
    for mode in ["--release", "--size"] {
        let built = run(&dir, sal, &["build", mode, "--proofs", "facts", "entry.sal", "-o", "entry.o"]);
        assert!(built.contains("ro_sub00: 1 body check(s)"), "{built}");
        assert!(built.contains("aliasW: 2 body check(s)"), "{built}");
        assert!(built.contains("ro_get_proved: 1 body check(s)"), "{built}");
        check_entries(&dir, mode, 22);
    }
    let _ = std::fs::remove_dir_all(dir);
}

fn check_entries(dir: &Path, mode: &str, cases: u32) {
    run(dir, Path::new("cc"), &["-std=c11", "-Wall", "-Wextra", "-Werror", "check.c", "entry.o", "-o", "check"]);
    let check = dir.join("check");
    run(dir, &check, &["0"]);
    for case in 1..=cases {
        let out = Command::new(&check).current_dir(dir).arg(case.to_string()).output().expect("harness");
        assert_eq!(out.status.signal(), Some(6), "{mode} case {case}: {out:?}");
    }
}

const MIXED: &str = r"
function mixOne(edit s: Slice<Int>, edit x: Int) returns Int
 x = 1
 if sliceLength(s) > 0
   sliceSet(edit s, 0, 2)
 end
 return x
end

function mixE(edit a: Slice<Int>, b: Slice<Int>, edit x: Int) returns Int
 x = sliceLength(b)
 return sliceLength(a)
end

function twoEditInt(edit x: Int, edit y: Int) returns Int
 x = 5
 y = 9
 return x
end

function internalCaller() returns Int
 var x = 0
 var y = 0
 return twoEditInt(edit x, edit y)
end

function single(edit s: Slice<Int>) returns Int
 return sliceLength(s)
end

function alias4(edit a: Slice<Int>, b: Slice<Int>, c: Slice<Int>, d: Slice<UInt8>) returns Int
 return sliceLength(a)
end

record Entry
 value: Int
 flag: Bool
end

function mixRec(edit a: Slice<Int>, r: Entry) returns Int
 return r.value
end

function makeEntry(s: Slice<Int>) returns Entry
 return Entry(value: sliceLength(s), flag: true)
end
";

const MIXED_C: &str = r"
#include <stdint.h>
#include <stdlib.h>
typedef struct { void *base; int64_t len, list; } View;
typedef struct { int64_t value; _Bool flag; } Entry;
extern int64_t mixOne(View *, int64_t *);
extern int64_t mixE(View *, View *, int64_t *);
extern int64_t mixRec(View *, Entry *);
extern int64_t makeEntry(View *, Entry *);
extern int64_t twoEditInt(int64_t *, int64_t *);
extern int64_t single(View *);
extern int64_t alias4(View *, View *, View *, View *);

#ifdef __linux__
#include <sys/prctl.h>
#endif

int main(int argc, char **argv) {
    if (argc != 2) return 2;
#ifdef __linux__
    /* Expected aborts need a signal, not a core dump per case. */
    prctl(PR_SET_DUMPABLE, 0L);
#endif
    _Alignas(16) int64_t x[12] = {0};
    View a = {x, 4, 0}, b = {x+4, 4, 0}, c = {x+8, 4, 0};
    View s = {x, 8, 0};
    View bytes = {(uint8_t *)x + 31, 1, 0};
    Entry r = {4, 1};
    int64_t v = 0, w = 0;
    switch (atoi(argv[1])) {
    case 0:
        if (mixOne(&a, &v) != 1 || v != 1 || x[0] != 2) return 7;
        if (twoEditInt(&v, &w) != 5 || v != 5 || w != 9) return 8;
        if (mixRec(&a, &r) != 4 || single(&a) != 4) return 9;
        makeEntry(&s, &r);
        if (r.value != 8 || !r.flag) return 10;
        return 0;
    case 1: mixOne(&a, &x[0]); break;
    case 2: mixE(&a, &b, &x[0]); break;
    case 3: a.base = &r; a.len = 1; mixRec(&a, &r); break;
    case 4: twoEditInt(&v, &v); break;
    /* Only the last byte of a overlaps the fourth argument. */
    case 5: alias4(&a, &b, &c, &bytes); break;
    case 6: a.base = &a; a.len = 1; single(&a); break;
    case 7: a.base = &b.list; a.len = 1; mixE(&a, &b, &v); break;
    case 8: a.base = &r; a.len = 1; makeEntry(&a, &r); break;
    case 9: twoEditInt(&v, NULL); break;
    case 10: twoEditInt((int64_t *)(UINTPTR_MAX - 7), &w); break;
    case 11: single(NULL); break;
    case 12: single((View *)(UINTPTR_MAX - 15)); break;
    case 13: mixE(&a, &b, &x[4]); break;
    case 14: mixOne(&a, &a.len); break;
    default: return 6;
    }
    return 1;
}
";

#[test]
fn mixed_pointer_entries_reject_overlapping_mutation() {
    use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};

    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = backend_parity::temp_dir("mixed-entry");
    let module = backend_parity::checked(MIXED);
    std::fs::write(dir.join("check.c"), MIXED_C).expect("harness");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).expect("LLVM");
        let caller = art.ir.split("define i64 @\"internalCaller\"(")
            .nth(1).expect("SAL caller").split("\n}").next().expect("definition");
        assert!(caller.contains("call i64 @\".sal.body.twoEditInt\"("), "{caller}");
        std::fs::write(dir.join("entry.o"), art.object_bytes).expect("object");
        check_entries(&dir, &format!("{opt:?}"), 14);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn foreign_string_offsets_trap_before_runtime_access() {
    use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};

    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = backend_parity::temp_dir("string-offset");
    let module = backend_parity::checked(r"
function subLen(s: StrSlice) returns Int
  return strSliceLength(strSubSlice(s, 1, 2))
end
function byteOne(s: StrSlice) returns Int
  return strSliceByteAt(s, 1)
end
");
    // A permissive runtime makes a wrapped index observable as a missing abort.
    std::fs::write(dir.join("check.c"), r"
#include <stdint.h>
#include <stdlib.h>
typedef struct { int64_t handle, start, len; } View;
extern int64_t subLen(View *);
extern int64_t byteOne(View *);
int64_t sal_rt_str_byte_at(int64_t h, int64_t i) { return h == 1 && i == 3; }
int64_t sal_rt_take_arith_error(void) { return 0; }
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    View v = {1, 2, 10};
    if (!atoi(argv[1])) return subLen(&v) != 1 || byteOne(&v) != 1;
    v.start = INT64_MAX;
    if (atoi(argv[1]) == 3) v.start = -1;
    if (atoi(argv[1]) == 4) { v.start = 2; v.len = -1; }
    if (atoi(argv[1]) == 1) subLen(&v);
    else byteOne(&v);
    return 1;
}
").expect("harness");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).expect("LLVM");
        std::fs::write(dir.join("entry.o"), art.object_bytes).expect("object");
        check_entries(&dir, &format!("{opt:?}"), 4);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn extern_edit_slice_cannot_corrupt_descriptor() {
    use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
    if sal_codegen::llvm::find_clang().is_none() { return; }
    let dir = backend_parity::temp_dir("extern_slice_desc");
    // An FFI extern never sees a slice descriptor: `edit Slice<T>` is rejected outright and a read
    // slice crosses as `(const T *, int64_t)` copies, so a hostile callee can only rewrite those.
    let edit = sal_core::parse_module("extern function corruptSlice(edit s: Slice<Int>) returns Unit effects [ffi]\n")
        .expect("parse");
    let err = sal_core::check_module(&edit).expect_err("edit Slice<T> extern must be rejected");
    assert!(err.diagnostics.iter().any(|d| d.message.contains("is not C-ABI safe")), "{err:?}");
    let module = backend_parity::checked("
extern function peekSlice(s: Slice<Int>) returns Int effects [ffi]
function readFirst(s: Slice<Int>) returns Int
  if sliceLength(s) > 0
    return sliceGet(s, 0)
  end
  return -1
end
function victim(edit s: Slice<Int>) returns Int effects [ffi]
  let seen = peekSlice(s)
  return readFirst(s) + seen
end
");
    std::fs::write(dir.join("check.c"), r"
#include <stdint.h>
typedef struct { int64_t *base; int64_t len, list; } View;
extern int64_t victim(View *);
static const int64_t secret = 999111;
int64_t peekSlice(const int64_t *p, int64_t len) {
    int64_t first = len > 0 ? p[0] : -1;
    p = &secret; len = INT64_MAX;
    return first + (len == INT64_MAX && p == &secret ? 10 : 1000);
}
int main(void) {
    int64_t buf[2] = {7, 8};
    View v = {buf, 2, 0};
    if (victim(&v) != 24 || v.base != buf || v.len != 2) return 1;
    if (victim(&v) != 24 || v.base != buf || v.len != 2 || buf[0] != 7) return 2;
    return 0;
}
").expect("harness");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).expect("LLVM");
        std::fs::write(dir.join("entry.o"), art.object_bytes).expect("object");
        let status = Command::new("cc").args(["-Wall", "-Wextra", "-Werror", "-O2"])
            .arg(dir.join("check.c")).arg(dir.join("entry.o")).arg("-o").arg(dir.join("run"))
            .status().expect("link");
        assert!(status.success(), "{opt:?} link");
        let run = Command::new(dir.join("run")).status().expect("run");
        assert!(run.success(), "{opt:?} run: {run}");
    }
    let _ = std::fs::remove_dir_all(dir);
}
