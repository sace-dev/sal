//! V2 App 4 / App 3 C11 regressions, each built under `cc -std=c11 -Wall -Wextra -Werror` (plus
//! ASan / UBSan, and `-flto -Wlto-type-mismatch` where `cc` supports them) and run:
//!
//! * P0: `--header` always declares the ABI `sal emit c` exports for the same flags (the C ABI,
//!   or the native object ABI under `--abi=native` or when externs / `edit` views need it).
//! * P1-B: two emitted translation units (`__sal_*` helpers, wrapped implementations and the
//!   weak `--fault=flag` pair) link into one program.
//! * P1-C: an exported SAL function never defines a reserved C / libc / runtime symbol.
//! * P1-D: exported `Slice` / `edit Slice` entry points trap on hostile views (fault code 5).
//! * P1-B5: `--fault=flag` exits zero secret `match` bindings and secret construction temps.

use super::{c_opts, cc_available, sanitizers};
use crate::common::{TempDir, check_sal};
use sal_emit::emit::{CAbi, emit_c_with_abi};
use sal_emit::emit_c_with_options;
use std::fs;
use std::path::Path;
use std::process::Command;

const ABI_SAL: &str = "record Pt\n  x: Int32\n  y: Int64\nend\nchoice Mode\n  Fast\n  Slow\nend\n\
function mk(x: Int32) returns Pt\n  return Pt(x: x, y: 7)\nend\n\
function sumv(xs: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(xs)\n    t = t + sliceGet(xs, i)\n  end\n  return t\nend\n\
function isPos(b: Bool, x: Int) returns Bool\n  return b and x > 0\nend\n\
function weight(m: Mode, p: Pt) returns Int\n  return match m\n    case Fast\n      p.y\n    case Slow\n      (p.x as Int64) * 2\n  end\nend\n";

const FILL_SAL: &str = "function fill(edit s: Slice<Int>, v: Int)\n  for i in 0..sliceLength(s)\n    sliceSet(edit s, i, v + i)\n  end\nend\n";

/// A caller of [`ABI_SAL`] written only against the standalone C ABI header.
const C_CALLER: &str = "#include \"sal.h\"\n#include <stdio.h>\nint main(void) {\n    int64_t xs[3] = {1, 2, 3};\n    sal_slice_int64_t v = {xs, 3};\n\
    Pt p = mk(5);\n    Mode m = Mode_Slow;\n    printf(\"%d %lld %lld %d %lld\\n\", (int)p.x, (long long)p.y, (long long)sumv(v), (int)isPos(true, 4), (long long)weight(m, &p));\n    return 0;\n}\n";

/// The same caller against the native object ABI header (`fill` only with [`FILL_SAL`]).
const NATIVE_CALLER: &str = "#include \"sal.h\"\n#include <stdio.h>\nint main(void) {\n    int64_t xs[3] = {1, 2, 3};\n    sal_slice_int64_t v = {xs, 3, 0};\n\
    Pt p = {0, 0};\n    mk(5, &p);\n    Mode m = Mode_Slow;\n    printf(\"%d %lld %lld %d %lld\", (int)p.x, (long long)p.y, (long long)sumv(&v), (int)isPos(1, 4), (long long)weight(&m, &p));\n\
#ifdef HAS_FILL\n    fill(&v, 10);\n    printf(\" %lld\", (long long)(xs[0] + xs[1] + xs[2]));\n#endif\n    printf(\"\\n\");\n    return 0;\n}\n";

/// `-flto -Wlto-type-mismatch` when `cc` links an LTO program with them under `-Werror`.
fn lto(dir: &Path) -> Vec<&'static str> {
    let flags = ["-O2", "-flto", "-Wlto-type-mismatch"];
    let ok = fs::write(dir.join("lto_probe.c"), "int main(void) { return 0; }\n").is_ok()
        && Command::new("cc").current_dir(dir).args(["-Werror"]).args(flags).args(["lto_probe.c", "-o", "lto_probe"]).output().is_ok_and(|o| o.status.success());
    if ok { flags.to_vec() } else { Vec::new() }
}

/// Writes `files` into a fresh dir, links them (once with sanitizers, once with LTO when
/// supported) and returns each build's stdout for `args`.
fn link_and_run(label: &str, files: &[(&str, &str)], defines: &[&str], args: &[&str]) -> Vec<(String, bool)> {
    let dir = TempDir::new(label);
    for (name, body) in files {
        fs::write(dir.path().join(name), body).expect("write source");
    }
    let sources: Vec<&str> = files.iter().map(|(n, _)| *n).filter(|n| n.ends_with(".c")).collect();
    let mut runs = Vec::new();
    for (i, extra) in [sanitizers(dir.path()), lto(dir.path())].into_iter().enumerate() {
        if i == 1 && extra.is_empty() {
            continue;
        }
        let exe = format!("prog{i}");
        let built = Command::new("cc").current_dir(dir.path()).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-g"]).args(&extra).args(defines)
            .args(&sources).args(["-o", &exe]).output().expect("run cc");
        let all: String = files.iter().map(|(n, b)| format!("--- {n} ---\n{b}\n")).collect();
        assert!(built.status.success(), "{label}: cc {extra:?} failed:\n{}\n{all}", super::common::output_text(&built));
        let run = Command::new(dir.path().join(&exe)).args(args).output().expect("run prog");
        runs.push((String::from_utf8_lossy(&run.stdout).trim().to_string(), run.status.success()));
    }
    runs
}

#[test]
fn p0_header_declares_the_abi_emit_c_exports_with_and_without_native_views() {
    let plain = check_sal(ABI_SAL);
    let viewed = check_sal(&format!("{ABI_SAL}{FILL_SAL}"));
    for (label, module, abi, native, fill) in [("c", &plain, CAbi::Auto, false, false), ("c_native", &plain, CAbi::Native, true, false), ("edit", &viewed, CAbi::Auto, true, true), ("edit_native", &viewed, CAbi::Native, true, true)] {
        let body = emit_c_with_abi(module, c_opts(false, false), abi).unwrap_or_else(|e| panic!("{label}: emit c: {e}"));
        let hdr = emit_c_with_abi(module, c_opts(true, false), abi).unwrap_or_else(|e| panic!("{label}: emit c --header: {e}"));
        let marker = if native { "/* Native ABI" } else { "/* C ABI of `sal emit c`" };
        assert!(hdr.contains(marker), "{label}: header names its ABI:\n{hdr}");
        assert_eq!(body.contains("int64_t mk(int32_t x, Pt *restrict sal_dst)"), native, "{label}: body exports the header's `mk`:\n{body}");
        if !cc_available() {
            continue;
        }
        let caller = if native { NATIVE_CALLER } else { C_CALLER };
        let defines: &[&str] = if fill { &["-DHAS_FILL"] } else { &[] };
        let expected = if defines.is_empty() { "5 7 6 1 10" } else { "5 7 6 1 10 33" };
        for (out, ok) in link_and_run(&format!("v2a4_p0_{label}"), &[("sal.h", &hdr), ("sal.c", &body), ("caller.c", caller)], defines, &[]) {
            assert!(ok && out == expected, "{label}: `{out}` (ok = {ok})\n{hdr}\n{body}");
        }
    }
}

const LINK_A: &str = "record Pt\n  x: Int\nend\nfunction aSame(x: Int) returns Bool\n  return Pt(x: x) == Pt(x: 3)\nend\n\
function aSum(xs: Slice<Int>, d: Int) returns Int\n  return sliceGet(xs, 0) + 10 / d\nend\n";

const LINK_B: &str = "record Pt\n  x: Int\nend\nfunction bSame(x: Int) returns Bool\n  return Pt(x: x) == Pt(x: 4)\nend\n\
function bSum(xs: Slice<Int>, d: Int) returns Int\n  return sliceGet(xs, 1) + 10 / d\nend\n";

const LINK_MAIN: &str = "#include <stdbool.h>\n#include <stdint.h>\n#include <stdio.h>\ntypedef struct { const int64_t *base; int64_t len; } View;\n\
extern int sal_fault;\nextern int sal_fault_code;\nbool aSame(int64_t x);\nbool bSame(int64_t x);\nint64_t aSum(View xs, int64_t d);\nint64_t bSum(View xs, int64_t d);\n\
int main(void) {\n    int64_t xs[2] = {5, 6};\n    View v = {xs, 2};\n    int sa = (int)aSame(3), sb = (int)bSame(3);\n\
    long long a = (long long)aSum(v, 2), b = (long long)bSum(v, 0);\n    printf(\"%d %d %lld %lld %d/%d\\n\", sa, sb, a, b, sal_fault, sal_fault_code);\n    return 0;\n}\n";

#[test]
fn p1_b_two_emitted_translation_units_link_together() {
    let a = emit_c_with_options(&check_sal(LINK_A), c_opts(false, true)).expect("emit a");
    let b = emit_c_with_options(&check_sal(LINK_B), c_opts(false, true)).expect("emit b");
    for c in [&a, &b] {
        assert!(c.contains("static bool __sal_eq_Pt(") && c.contains("__attribute__((weak)) int sal_fault = 0;"), "{c}");
    }
    if !cc_available() {
        return;
    }
    for (out, ok) in link_and_run("v2a4_p1b", &[("main.c", LINK_MAIN), ("ca.c", &a), ("cb.c", &b)], &[], &[]) {
        assert!(ok && out == "1 0 10 0 1/2", "`{out}` (ok = {ok})\n{a}\n{b}");
    }
}

#[test]
fn p1_c_exported_functions_never_define_reserved_c_symbols() {
    for name in ["memset", "malloc", "free", "abort", "exit", "main", "_start", "__stack_chk_fail", "pthread_create", "sal_fault", "sal_rt_dec_add"] {
        let module = check_sal(&format!("function {name}(x: Int) returns Int\n  return x\nend\n"));
        for header in [false, true] {
            let err = emit_c_with_options(&module, c_opts(header, false)).err().map(|e| e.to_string()).unwrap_or_default();
            assert!(err.contains("reserved C symbol"), "`{name}` (header = {header}) must be rejected: {err}");
        }
    }
    let ok = check_sal("function memsetLike(x: Int) returns Int\n  return x\nend\n");
    assert!(emit_c_with_options(&ok, c_opts(false, false)).is_ok());
}

const VIEWS_SAL: &str = "function sumv(xs: Slice<Int>) returns Int\n  var t = 0\n  for i in 0..sliceLength(xs)\n    t = t + sliceGet(xs, i)\n  end\n  return t\nend\n\
function copyTo(edit d: Slice<Int>, s: Slice<Int>) returns Int\n  for i in 0..sliceLength(s)\n    sliceSet(edit d, i, sliceGet(s, i))\n  end\n  return sliceLength(s)\nend\n\
function swapIn(edit a: Slice<Int>, edit b: Slice<Int>) returns Int\n  sliceSet(edit a, 0, sliceGet(b, 0))\n  return 1\nend\n";

/// The fault flag pair `VIEWS_MAIN` reads, for the abort-mode build that defines none.
const FLAGS_C: &str = "int sal_fault = 0;\nint sal_fault_code = 0;\n";

/// Hostile views against the native entry points: each case prints `result/fault/code`.
const VIEWS_MAIN: &str = "#include \"sal.h\"\n#include <stdio.h>\n#include <stdlib.h>\nextern int sal_fault;\nextern int sal_fault_code;\n\
#define RUN(e) do { sal_fault = 0; sal_fault_code = 0; long long r = (long long)(e); printf(\"%lld/%d/%d \", r, sal_fault, sal_fault_code); } while (0)\n\
int main(int argc, char **argv) {\n    (void)argv;\n    int64_t xs[4] = {1, 2, 3, 4}, ys[4] = {0, 0, 0, 0};\n\
    sal_slice_int64_t ok = {xs, 4, 0}, out = {ys, 4, 0}, null = {0, 3, 0}, neg = {xs, -1, 0}, huge = {xs, INT64_MAX / 4, 0};\n\
    sal_slice_int64_t lo = {xs, 3, 0}, hi = {xs + 1, 3, 0}, alias = ok;\n\
    if (argc > 1) { return (int)sumv(&null); }\n\
    RUN(sumv(&ok)); RUN(copyTo(&out, &ok)); RUN(swapIn(&out, &ok));\n\
    RUN(sumv(&null)); RUN(sumv(&neg)); RUN(sumv(&huge)); RUN(sumv(0));\n\
    RUN(copyTo(&hi, &lo)); RUN(swapIn(&lo, &hi)); RUN(swapIn(&ok, &alias));\n    printf(\"\\n\");\n    return 0;\n}\n";

#[test]
fn p1_d_exported_view_entry_points_trap_on_hostile_views() {
    let module = check_sal(VIEWS_SAL);
    let flag = emit_c_with_options(&module, c_opts(false, true)).expect("emit c --fault=flag");
    let abort = emit_c_with_options(&module, c_opts(false, false)).expect("emit c");
    let hdr = emit_c_with_options(&module, c_opts(true, true)).expect("emit c --header");
    assert!(flag.contains("static int64_t sal_impl_copyTo("), "views export through guarded wrappers:\n{flag}");
    if !cc_available() {
        return;
    }
    let expected = "10/0/0 4/0/0 1/0/0 0/1/5 0/1/5 0/1/5 0/1/5 0/1/5 0/1/5 0/1/5";
    for (out, ok) in link_and_run("v2a4_p1d", &[("sal.h", &hdr), ("sal.c", &flag), ("main.c", VIEWS_MAIN)], &[], &[]) {
        assert!(ok && out == expected, "`{out}` (ok = {ok})\n{flag}");
    }
    // Abort mode: a `NULL` base with elements aborts before any read (no ASan report).
    for (out, ok) in link_and_run("v2a4_p1d_abort", &[("sal.h", &hdr), ("sal.c", &abort), ("main.c", VIEWS_MAIN), ("flags.c", FLAGS_C)], &[], &["null"]) {
        assert!(!ok && out.is_empty(), "a hostile view must abort: `{out}`\n{abort}");
    }
    // The standalone C ABI (no `edit` views) guards its by-value views too.
    let plain = emit_c_with_options(&check_sal(&VIEWS_SAL[..VIEWS_SAL.find("function copyTo").unwrap_or(0)]), c_opts(false, true)).expect("emit plain");
    assert!(plain.contains("if (xs.len < 0 || (!xs.base && xs.len != 0)"), "{plain}");
}

const SECRET_SAL: &str = "record Key\n  k: Array<Int, 2>\n  n: Int\nend\n\
function viaMatch(x: Int, z: Int) returns Int\n  let o: Option<Secret<Int>> = Some(secret(x))\n  match o\n    case Some(q)\n      var i = 0\n\
      while i < 10\n        i = i + 10 / z\n      end\n      return i\n    case None\n      return 0\n  end\nend\n\
function viaTemp(x: Int, z: Int) returns Int\n  let a: Array<Int, 2> = [x, x + 1]\n  let key: Secret<Key> = secret(Key(k: a, n: x / z))\n  return 1\nend\n";

const SECRET_MAIN: &str = "#include <stdint.h>\n#include <stdio.h>\nextern int sal_fault;\nextern int sal_fault_code;\n\
int64_t viaMatch(int64_t x, int64_t z);\nint64_t viaTemp(int64_t x, int64_t z);\n\
#define RUN(e) do { sal_fault = 0; sal_fault_code = 0; long long r = (long long)(e); printf(\"%lld/%d/%d \", r, sal_fault, sal_fault_code); } while (0)\n\
int main(void) {\n    RUN(viaMatch(5, 1)); RUN(viaMatch(5, 0)); RUN(viaTemp(5, 1)); RUN(viaTemp(5, 0));\n    printf(\"\\n\");\n    return 0;\n}\n";

/// `sal_volatile_zero` of the stack value `name` (an array name decays: no `&`).
fn zero(name: &str) -> String {
    format!("sal_volatile_zero((volatile unsigned char *)&{name}, sizeof({name}));")
}

#[test]
fn p1_b5_fault_flag_scrubs_match_bindings_and_construction_temps() {
    let c = emit_c_with_options(&check_sal(SECRET_SAL), c_opts(false, true)).expect("emit c --fault=flag");
    // The `case Some(q)` binding is zeroed by the fault exits inside its arm.
    assert!(c.contains(&format!("{} return 0; }}", zero("q"))), "fault exits scrub the secret `match` binding:\n{c}");
    // The `Key` constructor temporary is zeroed by every later fault exit and once `key` is bound.
    let temp = c.split("Key sal_t").nth(1).and_then(|rest| rest.split(';').next()).map(|n| format!("sal_t{n}")).unwrap_or_default();
    let bound = c.split(&format!("Key key = {temp};")).nth(1).unwrap_or_default();
    assert!(!temp.is_empty() && bound.contains(&zero(&temp)), "the construction temporary `{temp}` is scrubbed on the normal path:\n{c}");
    let quotient = c.split(" = sal_div_i64(x, z);").next().and_then(|head| head.rsplit("int64_t ").next()).unwrap_or_default();
    let polled = c.lines().any(|l| l.contains("if (sal_fault) {") && l.contains(&zero(quotient)));
    assert!(!quotient.is_empty() && polled, "the fault exit scrubs the staged `{quotient}`:\n{c}");
    if !cc_available() {
        return;
    }
    for (out, ok) in link_and_run("v2a4_p1b5", &[("sal.c", &c), ("main.c", SECRET_MAIN)], &[], &[]) {
        assert!(ok && out == "10/0/0 0/1/2 1/0/0 0/1/2", "`{out}` (ok = {ok})\n{c}");
    }
}
