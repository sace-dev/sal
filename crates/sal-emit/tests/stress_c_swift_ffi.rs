//! Stress-test Wave 5B regressions for the C11 and Swift emitters.
//!
//! * P0-18a: standalone `sal emit c` calls a foreign `extern` with the exact C ABI of its own
//!   `--header` (and of LLVM / Cranelift): `Bool` as `int64_t`, records / choices / arrays by
//!   address, `Slice<T>` as `(ptr, len)`, `sret` and `Option` / `Result` status + `out` slots,
//!   and every foreign choice tag range-checked. The emitted C is linked with a C implementation
//!   compiled against `--header` (under ASan / UBSan when `cc` supports them) and run.
//! * P0-20d: under `--fault=flag`, a checked-arithmetic, bounds or `Decimal` trap inside a
//!   `while` loop leaves the function at once with the flag set instead of spinning forever.
//! * P1-30a: `Result<Unit, E>` compiles under `cc -std=c11 -Wall -Wextra -Werror` (body and
//!   `--header`).
//! * P1-30b: `sliceSet` on an `edit Slice<T>` of scalars runs in C11 and Swift (whose `ArraySlice`
//!   views are written back to the array they borrow).

mod common;

#[path = "stress_c_swift_ffi/v2_app4.rs"]
mod v2_app4;

use common::{TempDir, check_sal};
use sal_emit::{CEmitOptions, EmitTarget, emit_c_with_options, emit_module};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const ROWS_SAL: &str = "record Pt\n  x: Int32\n  y: Float64\n  tag: UInt8\nend\n\
choice Mode\n  Fast\n  Slow\nend\n\
extern function c_narrow(a: Int8, b: UInt8, c: Int16, d: UInt16, e: Int32, f: UInt32) returns Int64 effects [ffi]\n\
extern function c_wide(a: Int64, b: UInt64) returns UInt64 effects [ffi]\n\
extern function c_float(a: Float32, b: Float64) returns Float64 effects [ffi]\n\
extern function c_bool(b: Bool) returns Bool effects [ffi]\n\
extern function c_unit(x: Int64) returns Unit effects [ffi]\n\
extern function c_count() returns Int64 effects [ffi]\n\
extern function c_read_pt(p: Pt) returns Int64 effects [ffi]\n\
extern function c_edit_pt(edit p: Pt) returns Unit effects [ffi]\n\
extern function c_make_pt(x: Int32) returns Pt effects [ffi]\n\
extern function c_edit_n(edit n: Int64) returns Unit effects [ffi]\n\
extern function c_arr(a: Array<Int32, 4>) returns Int32 effects [ffi]\n\
extern function c_mode(m: Mode) returns Int32 effects [ffi]\n\
extern function c_sum(s: Slice<Int32>) returns Int64 effects [ffi]\n\
extern function c_find(k: Int64) returns Option<Int64> effects [ffi]\n\
extern function c_div(a: Int64, b: Int64) returns Result<Int64, Int32> effects [ffi]\n\
extern function c_opt_pt(k: Int32) returns Option<Pt> effects [ffi]\n\
function t_narrow() returns Int64 effects [ffi] do\n  let a: Int8 = -3\n  let b: UInt8 = 250\n  let c: Int16 = -300\n\
  let d: UInt16 = 65000\n  let e: Int32 = -70000\n  let f: UInt32 = 4000000000\n  return c_narrow(a, b, c, d, e, f)\nend\n\
function t_wide() returns Int64 effects [ffi] do\n  let b: UInt64 = 18446744073709551615\n  return c_wide(-5, b) as Int64\nend\n\
function t_float() returns Int64 effects [ffi] do\n  let a: Float32 = 1.5\n  return (c_float(a, 2.25) * 100.0) as Int64\nend\n\
function t_bool() returns Int64 effects [ffi] do\n  var n = 0\n  if c_bool(true)\n    n = n + 1\n  end\n\
  if c_bool(false)\n    n = n + 10\n  end\n  return n\nend\n\
function t_unit() returns Int64 effects [ffi] do\n  c_unit(4)\n  c_unit(5)\n  return c_count()\nend\n\
function t_record() returns Int64 effects [ffi] do\n  var p = Pt(x: 7, y: 0.5, tag: 3)\n  let before = c_read_pt(p)\n\
  c_edit_pt(edit p)\n  let q = c_make_pt(11)\n  return before * 1000000 + c_read_pt(p) * 1000 + (q.x as Int64) + (q.tag as Int64)\nend\n\
function t_edit() returns Int64 effects [ffi] do\n  var n: Int64 = 41\n  c_edit_n(edit n)\n  return n\nend\n\
function t_array() returns Int64 effects [ffi] do\n  let a: Array<Int32, 4> = [1, 2, 3, 4]\n  return c_arr(a) as Int64\nend\n\
function t_mode() returns Int64 effects [ffi] do\n  return (c_mode(Slow) * 10 + c_mode(Fast)) as Int64\nend\n\
function t_slice() returns Int64 effects [ffi] do\n  let xs: Array<Int32, 5> = [10, -20, 30, 40, 50]\n  return c_sum(subSlice(asSlice(xs), 1, 4))\nend\n\
function t_option() returns Int64 effects [ffi] do\n  return unwrapOr(c_find(4), -1) * 1000 + unwrapOr(c_find(5), -1)\nend\n\
function t_result() returns Int64 effects [ffi] do\n  let good = match c_div(84, 2)\n    case Ok(v)\n      v\n    case Err(code)\n      code as Int64\n  end\n\
  let bad = match c_div(1, 0)\n    case Ok(v)\n      v\n    case Err(code)\n      code as Int64\n  end\n  return good * 1000 + bad\nend\n\
function t_opt_record() returns Int64 effects [ffi] do\n  let some = match c_opt_pt(9)\n    case Some(p)\n      (p.x as Int64) * 100 + (p.tag as Int64)\n\
    case None\n      -1\n  end\n  let missing = match c_opt_pt(-1)\n    case Some(p)\n      p.x as Int64\n    case None\n      -2\n  end\n\
  return some * 10 + missing\nend\n";

/// The foreign side, written only against the `--header` prototypes (`ffi.h`).
const ROWS_C: &str = r#"#include "ffi.h"
#include <stdio.h>
static int64_t hits = 0;
int64_t c_narrow(int8_t a, uint8_t b, int16_t c, uint16_t d, int32_t e, uint32_t f) { return (int64_t)a + b + c + d + e + (int64_t)f; }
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
int64_t c_sum(const int32_t *s, int64_t s_len) { int64_t t = 0; for (int64_t i = 0; i < s_len; i++) t = t * 100 + s[i]; return t; }
int32_t c_find(int64_t k, int64_t *out) { if (k % 2) return 1; *out = k * 3; return 0; }
int32_t c_div(int64_t a, int64_t b, int64_t *out) { if (b == 0) return -7; *out = a / b; return 0; }
int32_t c_opt_pt(int32_t k, Pt *out) { out->x = 99; if (k < 0) return 3; out->x = k; out->y = 0.0; out->tag = 4; return 0; }
int main(void) {
    printf("%lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
        (long long)t_narrow(), (long long)t_wide(), (long long)t_float(), (long long)t_bool(), (long long)t_unit(),
        (long long)t_record(), (long long)t_edit(), (long long)t_array(), (long long)t_mode(), (long long)t_slice(),
        (long long)t_option(), (long long)t_result(), (long long)t_opt_record());
    return 0;
}
"#;

/// `ffi_c_abi.rs`'s hand-computed LLVM / Cranelift results for the same rows.
const ROWS_EXPECTED: &str = "3999994947 4 337 1 9 75093027 42 1234 21 -196960 11999 41993 9038";

const HOSTILE_SAL: &str = "choice Mode\n  Fast\n  Slow\nend\nrecord Cfg\n  id: Int32\n  mode: Mode\n  on: Bool\nend\n\
extern function h_mode(k: Int64) returns Mode effects [ffi]\n\
extern function h_cfg(k: Int64) returns Cfg effects [ffi]\n\
extern function h_opt(k: Int64) returns Option<Mode> effects [ffi]\n\
extern function h_edit(k: Int64, edit m: Mode) returns Unit effects [ffi]\n\
function pick(m: Mode) returns Int64 do\n  let table: Array<Int64, 2> = [10, 20]\n  let i = match m\n    case Fast\n      0\n    case Slow\n      1\n  end\n  return table[i]\nend\n\
function viaRet(k: Int64) returns Int64 effects [ffi] do\n  return pick(h_mode(k))\nend\n\
function viaRecord(k: Int64) returns Int64 effects [ffi] do\n  let c = h_cfg(k)\n  var n = pick(c.mode) + (c.id as Int64)\n\
  if c.on == true\n    n = n + 1000\n  end\n  return n\nend\n\
function viaOption(k: Int64) returns Int64 effects [ffi] do\n  return match h_opt(k)\n    case Some(m)\n      pick(m)\n    case None\n      -1\n  end\nend\n\
function viaEdit(k: Int64) returns Int64 effects [ffi] do\n  var m: Mode = Fast\n  h_edit(k, edit m)\n  return pick(m)\nend\n";

/// `k != 0` writes tag 99 into the two-variant `Mode`; `k == 0` valid tags and a `Bool` byte 2.
const HOSTILE_C: &str = r#"#include "ffi.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern int sal_fault;
extern int sal_fault_code;
static void put_tag(void *p, int64_t k, unsigned char good) { unsigned char v = k ? 99 : good; memcpy(p, &v, 1); }
void h_mode(int64_t k, Mode *sal_sret) { memset(sal_sret, 0, sizeof *sal_sret); put_tag(sal_sret, k, 1); }
void h_cfg(int64_t k, Cfg *sal_sret) { unsigned char two = 2; memset(sal_sret, 0, sizeof *sal_sret); sal_sret->id = 5; put_tag(&sal_sret->mode, k, 1); memcpy(&sal_sret->on, &two, 1); }
int32_t h_opt(int64_t k, Mode *sal_out) { put_tag(sal_out, k, 1); return 0; }
void h_edit(int64_t k, Mode *m) { put_tag(m, k, 1); }
int main(void) {
    printf("%lld %lld %lld %lld", (long long)viaRet(0), (long long)viaRecord(0), (long long)viaOption(0), (long long)viaEdit(0));
    int64_t (*via[4])(int64_t) = { viaRet, viaRecord, viaOption, viaEdit };
    for (int i = 0; i < 4; i++) {
        sal_fault = 0; sal_fault_code = 0;
        long long r = (long long)via[i](1);
        printf(" %lld/%d/%d", r, sal_fault, sal_fault_code);
    }
    printf("\n");
    return 0;
}
"#;

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn cc_available() -> bool {
    Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// `-fsanitize=address,undefined` when `cc` can link a sanitized program in `dir`.
fn sanitizers(dir: &Path) -> Vec<&'static str> {
    let flags = ["-fsanitize=address,undefined", "-fno-sanitize-recover=undefined"];
    let probe = dir.join("san_probe.c");
    let ok = fs::write(&probe, "int main(void) { return 0; }\n").is_ok()
        && Command::new("cc").current_dir(dir).args(flags).args(["san_probe.c", "-o", "san_probe"]).output().is_ok_and(|o| o.status.success())
        && Command::new(dir.join("san_probe")).output().is_ok_and(|o| o.status.success());
    if ok { flags.to_vec() } else { Vec::new() }
}

fn c_opts(header: bool, flag: bool) -> CEmitOptions {
    CEmitOptions { emit_header: header, fault_flag: flag }
}

/// Emits `src` as `sal.c` (with `opts`) and its `--header` as `ffi.h`, writes `host` as
/// `host.c`, builds both under `-std=c11 -Wall -Wextra -Werror` (plus sanitizers) and runs it.
fn build_and_run(label: &str, src: &str, host: &str, flag: bool) -> String {
    let module = check_sal(src);
    let c = emit_c_with_options(&module, c_opts(false, flag)).unwrap_or_else(|e| panic!("{label}: emit c: {e}"));
    let hdr = emit_c_with_options(&module, c_opts(true, flag)).unwrap_or_else(|e| panic!("{label}: emit c --header: {e}"));
    let dir = TempDir::new(label);
    fs::write(dir.path().join("sal.c"), &c).expect("write sal.c");
    fs::write(dir.path().join("ffi.h"), &hdr).expect("write ffi.h");
    fs::write(dir.path().join("host.c"), host).expect("write host.c");
    let san = sanitizers(dir.path());
    let built = Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-g"]).args(&san)
        .args(["sal.c", "host.c", "-o", "prog"]).output().expect("run cc");
    assert!(built.status.success(), "{label}: cc failed:\n{}\n--- sal.c ---\n{c}\n--- ffi.h ---\n{hdr}", text(&built));
    let run = Command::new(dir.path().join("prog")).output().expect("run prog");
    assert!(run.status.success(), "{label}: program failed {:?}:\n{}\n--- sal.c ---\n{c}", run.status, text(&run));
    String::from_utf8_lossy(&run.stdout).trim().to_string()
}

#[test]
fn p0_18a_foreign_externs_use_the_header_abi_and_link_with_header_c() {
    if !cc_available() {
        return;
    }
    let module = check_sal(ROWS_SAL);
    let c = emit_c_with_options(&module, c_opts(false, false)).expect("emit c");
    for proto in [
        "extern int64_t c_bool(int64_t b);",
        "extern void c_make_pt(int32_t x, Pt *sal_sret);",
        "extern int64_t c_sum(const int32_t *s, int64_t s_len);",
        "extern int32_t c_div(int64_t a, int64_t b, int64_t *sal_out);",
        "extern int32_t c_opt_pt(int32_t k, Pt *sal_out);",
    ] {
        assert!(c.contains(proto), "standalone C must declare the `--header` prototype `{proto}`:\n{c}");
    }
    assert!(c.contains("typedef uint8_t Mode;"), "choices crossing the C ABI use the header's tag width:\n{c}");
    assert_eq!(build_and_run("p018a_rows", ROWS_SAL, ROWS_C, false), ROWS_EXPECTED);
    assert_eq!(build_and_run("p018a_rows_flag", ROWS_SAL, ROWS_C, true), ROWS_EXPECTED);
}

#[test]
fn p0_18a_foreign_choice_tags_are_range_checked_and_bools_canonicalized() {
    if !cc_available() {
        return;
    }
    // Valid tags (and `on = 2` read as `true`), then tag 99 from each path faults with code 3.
    assert_eq!(build_and_run("p018a_hostile", HOSTILE_SAL, HOSTILE_C, true), "20 1025 20 20 0/1/3 0/1/3 0/1/3 0/1/3");
    let module = check_sal(HOSTILE_SAL);
    let c = emit_c_with_options(&module, c_opts(false, false)).expect("emit c");
    assert!(c.contains("if ((uint64_t)sal_r >= 2u) { abort(); }"), "abort mode traps on a hostile tag:\n{c}");
}

const FAULT_SAL: &str = "function spin(n: Int, z: Int) returns Int\n  var i = 0\n  while i < n\n    i = i + 10 / z\n  end\n  return i\nend\n\n\
function sget(n: Int, k: Int) returns Int\n  let xs: Array<Int, 3> = [1, 2, 3]\n  let s = asSlice(xs)\n  var i = 0\n  while i < n\n    i = i + sliceGet(s, k)\n  end\n  return i\nend\n\n\
function aget(n: Int, k: Int) returns Int\n  let xs: Array<Int, 3> = [1, 2, 3]\n  var i = 0\n  while i < n\n    i = i + xs[k]\n  end\n  return i\nend\n\n\
function step(z: Int) returns Int\n  return 6 / z\nend\n\n\
function viaCall(n: Int, z: Int) returns Int\n  var i = 0\n  while i < n\n    i = i + step(z)\n  end\n  return i\nend\n\n\
function decSpin(n: Int) returns Int\n  let big: Decimal = decimalFromScaled(9000000000000000000, 0)\n  var i = 0\n  while i < n\n\
    let sq = big * big * big\n    i = i + decimalScale(sq) + 1\n  end\n  return i\nend\n\n\
function store(n: Int, k: Int) returns Int\n  var xs: Array<Int, 3> = [0, 0, 0]\n  var i = 0\n  while i < n\n    arraySet(edit xs, k, 7)\n    i = i + 1\n  end\n  return xs[0]\nend\n\n\
function guarded(x: Int, z: Int) returns Int\n  let key: Secret<Int> = secret(x)\n  var i = 0\n  while i < 10\n    i = i + 10 / z\n  end\n  return i\nend\n";

const FAULT_MAIN: &str = r#"#include <stdint.h>
#include <stdio.h>
extern int sal_fault;
extern int sal_fault_code;
int64_t spin(int64_t n, int64_t z);
int64_t sget(int64_t n, int64_t k);
int64_t aget(int64_t n, int64_t k);
int64_t viaCall(int64_t n, int64_t z);
int64_t decSpin(int64_t n);
int64_t store(int64_t n, int64_t k);
int64_t guarded(int64_t x, int64_t z);
#define RUN(e) do { sal_fault = 0; sal_fault_code = 0; long long r = (long long)(e); printf("%lld/%d/%d ", r, sal_fault, sal_fault_code); } while (0)
int main(void) {
    RUN(spin(100, 1)); RUN(spin(100, 0)); RUN(sget(10, 1)); RUN(sget(10, 7)); RUN(aget(10, 2)); RUN(aget(10, -1));
    RUN(viaCall(10, 3)); RUN(viaCall(10, 0)); RUN(decSpin(10)); RUN(store(2, 0)); RUN(store(2, 3)); RUN(guarded(5, 1)); RUN(guarded(5, 0));
    printf("\n");
    return 0;
}
"#;

#[test]
fn p0_20d_fault_flag_traps_inside_while_loops_return_at_once() {
    if !cc_available() {
        return;
    }
    let module = check_sal(FAULT_SAL);
    let c = emit_c_with_options(&module, c_opts(false, true)).expect("emit c --fault=flag");
    assert!(c.contains("if (sal_fault) { return 0; }"), "every faulting value is polled:\n{c}");
    // The in-scope `Secret` local is volatile-zeroed before the early fault exit skips its `Drop`.
    let scrubbed = "if (sal_fault) { sal_volatile_zero((volatile unsigned char *)&key, sizeof(key)); return 0; }";
    assert!(c.contains(scrubbed), "a fault exit scrubs live secrets:\n{c}");
    let dir = TempDir::new("p020d");
    fs::write(dir.path().join("sal.c"), &c).expect("write sal.c");
    fs::write(dir.path().join("main.c"), FAULT_MAIN).expect("write main.c");
    let san = sanitizers(dir.path());
    let built = Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).args(&san)
        .args(["sal.c", "main.c", "-o", "prog"]).output().expect("run cc");
    assert!(built.status.success(), "cc failed:\n{}\n{c}", text(&built));
    // A hang here is the bug: `timeout` turns it into a failure instead of a stuck suite.
    let run = Command::new("timeout").arg("20").arg(dir.path().join("prog")).output().expect("run prog");
    assert!(run.status.success(), "fault-flag program hung or crashed {:?}:\n{}\n{c}", run.status, text(&run));
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "100/0/0 0/1/2 10/0/0 0/1/5 12/0/0 0/1/5 10/0/0 0/1/2 0/1/1 7/0/0 0/1/5 10/0/0 0/1/2",
        "{c}"
    );
}

const UNIT_SAL: &str = "function outcome(x: Int) returns Result<Unit, Int>\n  if x < 0\n    return Err(x)\n  end\n  return Ok()\nend\n\n\
function useOutcome(x: Int) returns Int\n  return match outcome(x)\n    case Ok(u)\n      1\n    case Err(e)\n      e\n  end\nend\n";

#[test]
fn p1_30a_result_unit_compiles_as_c11_body_and_header() {
    let module = check_sal(UNIT_SAL);
    let c = emit_c_with_options(&module, c_opts(false, false)).expect("emit c");
    let hdr = emit_c_with_options(&module, c_opts(true, false)).expect("emit c --header");
    for out in [&c, &hdr] {
        assert!(!out.contains("void value;"), "C11 has no `void` members:\n{out}");
        assert!(out.contains("uint8_t value;"), "`Ok(Unit)` keeps a one-byte member:\n{out}");
    }
    if !cc_available() {
        return;
    }
    let dir = TempDir::new("p130a");
    fs::write(dir.path().join("sal.c"), &c).expect("write sal.c");
    fs::write(dir.path().join("sal.h"), &hdr).expect("write sal.h");
    fs::write(dir.path().join("main.c"), "#include \"sal.h\"\n#include <stdio.h>\nint main(void) {\n\
        printf(\"%lld %lld\\n\", (long long)useOutcome(3), (long long)useOutcome(-4));\n  return 0;\n}\n").expect("write main.c");
    let built = Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "sal.c", "main.c", "-o", "prog"]).output().expect("run cc");
    assert!(built.status.success(), "cc failed:\n{}\n{c}\n{hdr}", text(&built));
    let run = Command::new(dir.path().join("prog")).output().expect("run prog");
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "1 -4", "{}", text(&run));
}

const SLICE_SAL: &str = "function fill(edit s: Slice<Int>, v: Int)\n  for i in 0..sliceLength(s)\n    sliceSet(edit s, i, v + i)\n  end\nend\n\n\
function bump(edit s: Slice<Int>, i: Int) returns Int\n  sliceSet(edit s, i, sliceGet(s, i) + 100)\n  return sliceGet(s, i)\nend\n\n\
function useFill(k: Int) returns Int\n  var buf: Array<Int, 4> = [0; 4]\n  fill(subSliceEdit(asEditSlice(edit buf), 1, 3), 10)\n\
  sliceSet(asEditSlice(edit buf), 0, 5)\n  let b = bump(asEditSlice(edit buf), k)\n\
  return b * 10000 + buf[0] * 1000 + buf[1] * 100 + buf[2] * 10 + buf[3]\nend\n";

#[test]
fn p1_30b_slice_set_on_edit_slices_runs_in_c11_and_swift() {
    let module = check_sal(SLICE_SAL);
    let c = emit_c_with_options(&module, c_opts(false, false)).expect("emit c");
    let swift = emit_module(&module, EmitTarget::Swift).expect("emit swift");
    if cc_available() {
        let dir = TempDir::new("p130b");
        fs::write(dir.path().join("sal.c"), &c).expect("write sal.c");
        fs::write(dir.path().join("main.c"), "#include <stdint.h>\n#include <stdio.h>\nint64_t useFill(int64_t k);\n\
            int main(int argc, char **argv) {\n  (void)argv;\n  printf(\"%lld\\n\", (long long)useFill(argc > 1 ? 9 : 3));\n  return 0;\n}\n").expect("write main.c");
        let san = sanitizers(dir.path());
        let built = Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).args(&san)
            .args(["sal.c", "main.c", "-o", "prog"]).output().expect("run cc");
        assert!(built.status.success(), "cc failed:\n{}\n{c}", text(&built));
        let run = Command::new(dir.path().join("prog")).output().expect("run prog");
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "1006210", "{}\n{c}", text(&run));
        // An out-of-range `sliceSet` traps like `sliceGet`.
        let oob = Command::new(dir.path().join("prog")).arg("oob").output().expect("run prog oob");
        assert!(!oob.status.success(), "index 9 of a 4-element view must trap:\n{}", text(&oob));
    }
    swift_check(&swift);
}

/// Compiles emitted Swift with a `main.swift` printing `useFill(3)` and runs it (when a Swift
/// toolchain is installed): writes through `asEditSlice` / `subSliceEdit` views reach the array.
fn swift_check(swift: &str) {
    if !Command::new("swiftc").arg("--version").output().is_ok_and(|o| o.status.success()) {
        return;
    }
    let dir = TempDir::new("p130b_swift");
    fs::write(dir.path().join("sal.swift"), swift).expect("write sal.swift");
    fs::write(dir.path().join("main.swift"), "print(useFill(3))\n").expect("write main.swift");
    let out = Command::new("swiftc").current_dir(dir.path()).args(["sal.swift", "main.swift", "-o", "prog"]).output().expect("run swiftc");
    assert!(out.status.success(), "swiftc rejected emitted Swift:\n{}\n{swift}", text(&out));
    let run = Command::new(dir.path().join("prog")).output().expect("run swift prog");
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "1006210", "{}\n{swift}", text(&run));
}
