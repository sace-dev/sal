//! SAL 1.1.4 Track D3 gate: typed `extern` C ABI with `effects [ffi]`.
//!
//! Every row of the C-ABI table (`docs/design/SAL_1_1_4_SECRET_AND_TOOLING.md` §4) is one
//! foreign extern below. The `sal emit c --header` output must compile with
//! `cc -std=c11 -Wall -Werror` against a C implementation of every extern (so each prototype
//! matches its definition), and that C code linked with both `sal build --release` (LLVM) and
//! `sal build` (Cranelift AOT) must produce the exact expected results. The in-process JIT links
//! only `sal_rt_*` symbols, so the two object backends are compared with each other and with
//! the hand-computed values. The negative half checks that `sal check` rejects a missing
//! `effects [ffi]`, a caller without `ffi`, `Secret<T>` passed to an extern, and non-C types.
//! [`hostile`] holds the red-team regressions (hostile choice tags, reserved names, arrays in
//! slices, empty strings).

use std::fs;
use std::process::Command;
use common::{TempDir, output_text as text, runtime_link, sal};

#[path = "ffi_c_abi/hostile.rs"]
mod hostile;

const ROWS_SAL: &str = "\
record Pt
  x: Int32
  y: Float64
  tag: UInt8
end
choice Mode
  Fast
  Slow
end
extern function c_narrow(a: Int8, b: UInt8, c: Int16, d: UInt16, e: Int32, f: UInt32) returns Int64 effects [ffi]
extern function c_wide(a: Int64, b: UInt64) returns UInt64 effects [ffi]
extern function c_float(a: Float32, b: Float64) returns Float64 effects [ffi]
extern function c_bool(b: Bool) returns Bool effects [ffi]
extern function c_unit(x: Int64) returns Unit effects [ffi]
extern function c_count() returns Int64 effects [ffi]
extern function c_read_pt(p: Pt) returns Int64 effects [ffi]
extern function c_edit_pt(edit p: Pt) returns Unit effects [ffi]
extern function c_make_pt(x: Int32) returns Pt effects [ffi]
extern function c_edit_n(edit n: Int64) returns Unit effects [ffi]
extern function c_arr(a: Array<Int32, 4>) returns Int32 effects [ffi]
extern function c_mode(m: Mode) returns Int32 effects [ffi]
extern function c_sum(s: Slice<Int32>) returns Int64 effects [ffi]
extern function c_count_a(s: StrSlice) returns Int64 effects [ffi]
extern function c_find(k: Int64) returns Option<Int64> effects [ffi]
extern function c_div(a: Int64, b: Int64) returns Result<Int64, Int32> effects [ffi]
extern function c_opt_pt(k: Int32) returns Option<Pt> effects [ffi]
function t_narrow() returns Int64 effects [ffi] do
  let a: Int8 = -3
  let b: UInt8 = 250
  let c: Int16 = -300
  let d: UInt16 = 65000
  let e: Int32 = -70000
  let f: UInt32 = 4000000000
  return c_narrow(a, b, c, d, e, f)
end
function t_wide() returns Int64 effects [ffi] do
  let b: UInt64 = 18446744073709551615
  return c_wide(-5, b) as Int64
end
function t_float() returns Int64 effects [ffi] do
  let a: Float32 = 1.5
  return (c_float(a, 2.25) * 100.0) as Int64
end
function t_bool() returns Int64 effects [ffi] do
  var n = 0
  if c_bool(true)
    n = n + 1
  end
  if c_bool(false)
    n = n + 10
  end
  return n
end
function t_unit() returns Int64 effects [ffi] do
  c_unit(4)
  c_unit(5)
  return c_count()
end
function t_record() returns Int64 effects [ffi] do
  var p = Pt(x: 7, y: 0.5, tag: 3)
  let before = c_read_pt(p)
  c_edit_pt(edit p)
  let q = c_make_pt(11)
  return before * 1000000 + c_read_pt(p) * 1000 + (q.x as Int64) + (q.tag as Int64)
end
function t_edit() returns Int64 effects [ffi] do
  var n: Int64 = 41
  c_edit_n(edit n)
  return n
end
function t_array() returns Int64 effects [ffi] do
  let a: Array<Int32, 4> = [1, 2, 3, 4]
  return c_arr(a) as Int64
end
function t_mode() returns Int64 effects [ffi] do
  return (c_mode(Slow) * 10 + c_mode(Fast)) as Int64
end
function t_slice() returns Int64 effects [ffi] do
  let xs: Array<Int32, 5> = [10, -20, 30, 40, 50]
  return c_sum(subSlice(asSlice(xs), 1, 4))
end
function t_str() returns Int64 effects [ffi] do
  let s = \"banana bread\"
  return c_count_a(strSubSlice(asStrSlice(s), 0, 6)) * 10 + c_count_a(asStrSlice(s))
end
function t_option() returns Int64 effects [ffi] do
  return unwrapOr(c_find(4), -1) * 1000 + unwrapOr(c_find(5), -1)
end
function t_result() returns Int64 effects [ffi] do
  let good = match c_div(84, 2)
    case Ok(v)
      v
    case Err(code)
      code as Int64
  end
  let bad = match c_div(1, 0)
    case Ok(v)
      v
    case Err(code)
      code as Int64
  end
  return good * 1000 + bad
end
function t_opt_record() returns Int64 effects [ffi] do
  let some = match c_opt_pt(9)
    case Some(p)
      (p.x as Int64) * 100 + (p.tag as Int64)
    case None
      -1
  end
  let missing = match c_opt_pt(-1)
    case Some(p)
      p.x as Int64
    case None
      -2
  end
  return some * 10 + missing
end
";

const ROWS_C: &str = r#"#include "ffi.h"
#include <stdio.h>
static int64_t hits = 0;
int64_t c_narrow(int8_t a, uint8_t b, int16_t c, uint16_t d, int32_t e, uint32_t f) {
    return (int64_t)a + b + c + d + e + (int64_t)f;
}
uint64_t c_wide(int64_t a, uint64_t b) { return b + (uint64_t)a + 10u; }
double c_float(float a, double b) { return (double)a * b; }
int64_t c_bool(int64_t b) { return b ? 7 : 0; }
void c_unit(int64_t x) { hits += x; }
int64_t c_count(void) { return hits; }
int64_t c_read_pt(const Pt *p) { return p->x * 10 + (int64_t)(p->y * 4.0) + p->tag; }
void c_edit_pt(Pt *p) { p->x += 1; p->y *= 2.0; p->tag = 9; }
void c_make_pt(int32_t x, Pt *sret) { sret->x = x * 2; sret->y = 1.0; sret->tag = 5; }
void c_edit_n(int64_t *n) { *n += 1; }
int32_t c_arr(const int32_t a[4]) { return a[0] * 1000 + a[1] * 100 + a[2] * 10 + a[3]; }
int32_t c_mode(const Mode *m) { return *m == Mode_Slow ? 2 : 1; }
int64_t c_sum(const int32_t *s, int64_t s_len) {
    int64_t t = 0;
    for (int64_t i = 0; i < s_len; i++) t = t * 100 + s[i];
    return t;
}
int64_t c_count_a(const uint8_t *s, int64_t s_len) {
    int64_t n = 0;
    for (int64_t i = 0; i < s_len; i++) n += s[i] == 'a';
    return n;
}
int32_t c_find(int64_t k, int64_t *out) {
    if (k % 2) return 1;
    *out = k * 3;
    return 0;
}
int32_t c_div(int64_t a, int64_t b, int64_t *out) {
    if (b == 0) return -7;
    *out = a / b;
    return 0;
}
int32_t c_opt_pt(int32_t k, Pt *out) {
    out->x = 99;
    if (k < 0) return 3;
    out->x = k;
    out->y = 0.0;
    out->tag = 4;
    return 0;
}
int main(void) {
    printf("%lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
        (long long)t_narrow(), (long long)t_wide(), (long long)t_float(), (long long)t_bool(),
        (long long)t_unit(), (long long)t_record(), (long long)t_edit(), (long long)t_array(),
        (long long)t_mode(), (long long)t_slice(), (long long)t_str(), (long long)t_option(),
        (long long)t_result(), (long long)t_opt_record());
    return 0;
}
"#;

/// The values `main` prints, computed by hand from `ROWS_SAL` and `ROWS_C`.
const EXPECTED: &str = "3999994947 4 337 1 9 75093027 42 1234 21 -196960 34 11999 41993 9038";

// @sace-calls build_both
#[test]
fn every_c_abi_row_links_header_c_and_both_native_backends() {
    let tmp = TempDir::new("ffi_rows");
    let protos = [
        "int64_t c_narrow(int8_t a, uint8_t b, int16_t c, uint16_t d, int32_t e, uint32_t f);",
        "int64_t c_bool(int64_t b);",
        "void c_unit(int64_t x);",
        "void c_make_pt(int32_t x, Pt *sal_sret);",
        "int64_t c_sum(const int32_t *s, int64_t s_len);",
        "int64_t c_count_a(const uint8_t *s, int64_t s_len);",
        "int32_t c_find(int64_t k, int64_t *sal_out);",
        "int32_t c_div(int64_t a, int64_t b, int64_t *sal_out);",
        "int32_t c_opt_pt(int32_t k, Pt *sal_out);",
    ];
    let exes = hostile::build_both(&tmp.0, ROWS_SAL, ROWS_C, &protos);
    let mut results = Vec::new();
    for (tag, exe) in exes {
        let run = Command::new(&exe).output().expect("run linked binary");
        assert!(run.status.success(), "{tag} binary failed: {}", text(&run));
        let got = String::from_utf8_lossy(&run.stdout).trim().to_string();
        assert_eq!(got, EXPECTED, "{tag} results");
        results.push(got);
    }
    assert!(!results.is_empty() && results.windows(2).all(|w| w[0] == w[1]), "LLVM and Cranelift AOT disagree: {results:?}");
}

#[test]
fn list_backed_slice_traps_instead_of_passing_a_list_index() {
    let tmp = TempDir::new("ffi_list");
    fs::write(tmp.0.join("l.sal"), "extern function c_len(s: Slice<Int64>) returns Int64 effects [ffi]\n\
        function viaList() returns Int64 effects [ffi, alloc] do\n  let xs: List<Int64> = listNew()\n  let _ = listPush(xs, 5)\n  return c_len(asSlice(xs))\nend\n").expect("write l.sal");
    fs::write(tmp.0.join("l.c"), "#include <stdint.h>\n#include <stdio.h>\nint64_t viaList(void);\n\
        int64_t c_len(const int64_t *p, int64_t n) { (void)p; return n; }\nint main(void) { printf(\"%lld\\n\", (long long)viaList()); return 0; }\n").expect("write l.c");
    for (tag, flags) in [("llvm", &["build", "--release"][..]), ("aot", &["build"][..])] {
        if tag == "llvm" && sal_codegen::llvm::find_clang().is_none() {
            continue;
        }
        let obj = format!("l_{tag}.o");
        let built = sal(&tmp.0, &[flags, &["l.sal", "-o", &obj]].concat());
        assert!(built.status.success(), "sal {flags:?}: {}", text(&built));
        let exe = tmp.0.join(format!("l_{tag}"));
        let link = Command::new("cc").current_dir(&tmp.0).args(["l.c", &obj, "-o"]).arg(&exe)
            .args(runtime_link(&String::from_utf8_lossy(&built.stdout))).output().expect("link");
        assert!(link.status.success(), "link {tag}: {}", text(&link));
        let run = Command::new(&exe).output().expect("run");
        // A trap ends the process by a signal (abort / ud2 / brk), never by a normal exit.
        assert!(run.status.code().is_none(), "{tag}: a List-backed view must trap, got {:?}: {}", run.status, text(&run));
    }
}

#[test]
fn sal_check_rejects_ffi_violations() {
    let tmp = TempDir::new("ffi_neg");
    for (label, src, want) in [
        ("missing ffi", "extern function hostTick(x: Int) returns Int effects [io]\n", "extern function `hostTick` must declare effects [ffi]"),
        (
            "caller without ffi",
            "extern function hostTick(x: Int) returns Int effects [ffi]\nfunction pure(x: Int) returns Int do\n  return hostTick(x)\nend\n",
            "effect violation: `pure`",
        ),
        (
            "secret to ffi sink",
            "extern function leak(x: Int) returns Unit effects [ffi]\nfunction f(s: Secret<Int>) returns Unit effects [ffi] do\n  leak(s)\n  return\nend\n",
            "Secret",
        ),
        ("secret param", "extern function sink(s: Secret<Int>) returns Unit effects [ffi]\n", "type `Secret<Int>` is not C-ABI safe in extern"),
        ("int128", "extern function wide(x: Int128) returns Int effects [ffi]\n", "type `Int128` is not C-ABI safe in extern"),
        ("string", "extern function name() returns String effects [ffi]\n", "type `String` is not C-ABI safe in extern"),
        ("list", "extern function all(xs: List<Int>) returns Int effects [ffi]\n", "type `List<Int>` is not C-ABI safe in extern"),
    ] {
        let path = tmp.0.join("neg.sal");
        fs::write(&path, src).expect("write neg.sal");
        let out = sal(&tmp.0, &["check", "neg.sal"]);
        assert!(!out.status.success(), "{label}: `sal check` must reject:\n{src}");
        assert!(text(&out).contains(want), "{label}: expected `{want}` in:\n{}", text(&out));
    }
}

mod common;
