//! D3 red-team regressions: hostile foreign code and names that used to slip past the C ABI.
//!
//! * A foreign extern may write any byte into a payload-free choice (`sret`, a record field, an
//!   `Option` payload, an `edit` argument, an array element). An out-of-range tag must trap at
//!   the call (`TRAP_CAST`) on both LLVM `-O3` and Cranelift AOT, never reach a `match` that
//!   indexes a table with it. Valid tags (and a non-canonical `Bool` byte) still run normally.
//! * `sal_rt_*` names are reserved for the runtime: declaring one skipped `effects [ffi]`, the
//!   C-ABI table and the `Secret<T>` sink. A C-keyword name is rejected too (the header would
//!   escape it, the object would not).
//! * `Slice<Array<T, N>>` parameters get a valid C11 prototype, `const T (*s)[N]`.
//! * The `StrSlice` of an empty string points at a real byte, not the dangling `0x1`.

use super::{TempDir, runtime_link, sal, text};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const HOSTILE_SAL: &str = "\
choice Mode
  Fast
  Slow
end
record Cfg
  id: Int32
  mode: Mode
  on: Bool
end
extern function h_mode(k: Int64) returns Mode effects [ffi]
extern function h_cfg(k: Int64) returns Cfg effects [ffi]
extern function h_opt(k: Int64) returns Option<Mode> effects [ffi]
extern function h_edit(k: Int64, edit m: Mode) returns Unit effects [ffi]
extern function h_modes(k: Int64) returns Array<Mode, 3> effects [ffi]
extern function h_empty(s: StrSlice) returns Int64 effects [ffi]
function pick(m: Mode) returns Int64 do
  let table: Array<Int64, 2> = [10, 20]
  let i = match m
    case Fast
      0
    case Slow
      1
  end
  return table[i]
end
function viaRet(k: Int64) returns Int64 effects [ffi] do
  return pick(h_mode(k))
end
function viaRecord(k: Int64) returns Int64 effects [ffi] do
  let c = h_cfg(k)
  var n = pick(c.mode) + (c.id as Int64)
  if c.on == true
    n = n + 1000
  end
  return n
end
function viaOption(k: Int64) returns Int64 effects [ffi] do
  return match h_opt(k)
    case Some(m)
      pick(m)
    case None
      -1
  end
end
function viaEdit(k: Int64) returns Int64 effects [ffi] do
  var m: Mode = Fast
  h_edit(k, edit m)
  return pick(m)
end
function viaArray(k: Int64) returns Int64 effects [ffi] do
  let ms = h_modes(k)
  return pick(ms[0]) + pick(ms[1]) * 100 + pick(ms[2]) * 10000
end
function viaEmpty() returns Int64 effects [ffi] do
  let s = \"\"
  return h_empty(asStrSlice(s))
end
";

/// `k != 0` writes tag 99 into a two-variant `Mode`; `k == 0` writes valid tags (and `on = 2`).
const HOSTILE_C: &str = r#"#include "ffi.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static void put_tag(void *p, int64_t k, unsigned char good) { unsigned char v = k ? 99 : good; memcpy(p, &v, 1); }
void h_mode(int64_t k, Mode *sal_sret) { memset(sal_sret, 0, sizeof *sal_sret); put_tag(sal_sret, k, 1); }
void h_cfg(int64_t k, Cfg *sal_sret) {
    unsigned char two = 2;
    memset(sal_sret, 0, sizeof *sal_sret);
    sal_sret->id = 5;
    put_tag(&sal_sret->mode, k, 1);
    memcpy(&sal_sret->on, &two, 1);
}
int32_t h_opt(int64_t k, Mode *sal_out) { put_tag(sal_out, k, 1); return 0; }
void h_edit(int64_t k, Mode *m) { put_tag(m, k, 1); }
void h_modes(int64_t k, Mode (*sal_sret)[3]) {
    memset(sal_sret, 0, sizeof *sal_sret);
    put_tag(&(*sal_sret)[1], 0, 1);
    put_tag(&(*sal_sret)[2], k, 1);
}
int64_t h_empty(const uint8_t *s, int64_t s_len) { return (uintptr_t)s >= 4096 && s_len == 0 ? 7 : -1; }
int main(int argc, char **argv) {
    const char *w = argc > 1 ? argv[1] : "ok";
    int64_t k = argc > 2 ? atoll(argv[2]) : 0;
    if (!strcmp(w, "ret")) printf("%lld\n", (long long)viaRet(k));
    if (!strcmp(w, "record")) printf("%lld\n", (long long)viaRecord(k));
    if (!strcmp(w, "option")) printf("%lld\n", (long long)viaOption(k));
    if (!strcmp(w, "edit")) printf("%lld\n", (long long)viaEdit(k));
    if (!strcmp(w, "array")) printf("%lld\n", (long long)viaArray(k));
    if (!strcmp(w, "ok")) {
        printf("%lld %lld %lld %lld %lld %lld\n", (long long)viaRet(0), (long long)viaRecord(0), (long long)viaOption(0),
            (long long)viaEdit(0), (long long)viaArray(0), (long long)viaEmpty());
    }
    return 0;
}
"#;

const ROWS2_SAL: &str = "\
extern function c_rows(s: Slice<Array<Int32, 4>>) returns Int64 effects [ffi]
function t_rows() returns Int64 effects [ffi] do
  let m: Array<Array<Int32, 4>, 3> = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]]
  return c_rows(subSlice(asSlice(m), 1, 3))
end
";

const ROWS2_C: &str = r#"#include "ffi.h"
#include <stdio.h>
int64_t c_rows(const int32_t (*s)[4], int64_t s_len) {
    int64_t t = 0;
    for (int64_t i = 0; i < s_len; i++) t = t * 1000 + s[i][0] * 100 + s[i][3];
    return t;
}
int main(void) { printf("%lld\n", (long long)t_rows()); return 0; }
"#;

/// `sal check`, `emit c --header` (into `ffi.h`, which must contain `protos`), a
/// `cc -std=c11 -Wall -Werror` compile of `host_c`, then one linked executable per native
/// backend (LLVM `--release` skipped without clang).
pub(super) fn build_both(dir: &Path, src: &str, host_c: &str, protos: &[&str]) -> Vec<(&'static str, PathBuf)> {
    fs::write(dir.join("ffi.sal"), src).expect("write ffi.sal");
    let checked = sal(dir, &["check", "ffi.sal"]);
    assert!(checked.status.success(), "sal check: {}", text(&checked));
    let header = sal(dir, &["emit", "c", "--header", "ffi.sal"]);
    assert!(header.status.success(), "sal emit c --header: {}", text(&header));
    let hdr = String::from_utf8_lossy(&header.stdout).to_string();
    for proto in protos {
        assert!(hdr.contains(proto), "missing `{proto}` in header:\n{hdr}");
    }
    fs::write(dir.join("ffi.h"), &hdr).expect("write ffi.h");
    fs::write(dir.join("host.c"), host_c).expect("write host.c");
    let cc = Command::new("cc").current_dir(dir).args(["-std=c11", "-Wall", "-Werror", "-c", "host.c", "-o", "host.o"]).output().expect("cc");
    assert!(cc.status.success(), "header + C impl must compile:\n{hdr}\n{}", text(&cc));
    let mut exes = Vec::new();
    for (tag, flags) in [("llvm", &["build", "--release"][..]), ("aot", &["build"][..])] {
        if tag == "llvm" && sal_codegen::llvm::find_clang().is_none() {
            eprintln!("skipping LLVM release row: no clang");
            continue;
        }
        let obj = format!("ffi_{tag}.o");
        let built = sal(dir, &[flags, &["ffi.sal", "-o", &obj]].concat());
        assert!(built.status.success(), "sal {flags:?}: {}", text(&built));
        let exe = dir.join(format!("ffi_{tag}"));
        let link = Command::new("cc").current_dir(dir).args(["host.o", &obj, "-o"]).arg(&exe)
            .args(runtime_link(&String::from_utf8_lossy(&built.stdout))).output().expect("link");
        assert!(link.status.success(), "link {tag}: {}", text(&link));
        exes.push((tag, exe));
    }
    assert!(!exes.is_empty(), "no native backend ran");
    exes
}

#[test]
fn hostile_choice_tags_trap_on_llvm_and_cranelift() {
    let tmp = TempDir::new("ffi_hostile");
    let protos = ["void h_modes(int64_t k, Mode (*sal_sret)[3]);", "int32_t h_opt(int64_t k, Mode *sal_out);"];
    for (tag, exe) in build_both(&tmp.0, HOSTILE_SAL, HOSTILE_C, &protos) {
        let ok = Command::new(&exe).arg("ok").output().expect("run ok");
        assert!(ok.status.success(), "{tag}: valid tags must run: {}", text(&ok));
        // Tags 1 (Slow) everywhere, a `Bool` byte of 2 read as `true`, and a real empty-string byte.
        assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "20 1025 20 20 202010 7", "{tag} results");
        for via in ["ret", "record", "option", "edit", "array"] {
            let run = Command::new(&exe).args([via, "1"]).output().expect("run hostile");
            assert!(
                run.status.code().is_none(),
                "{tag}/{via}: foreign tag 99 must trap, got {:?}: {}",
                run.status,
                text(&run)
            );
        }
    }
}

#[test]
fn slice_of_arrays_header_is_valid_c11_and_links() {
    let tmp = TempDir::new("ffi_rows2");
    for (tag, exe) in build_both(&tmp.0, ROWS2_SAL, ROWS2_C, &["int64_t c_rows(const int32_t (*s)[4], int64_t s_len);"]) {
        let run = Command::new(&exe).output().expect("run rows2");
        assert!(run.status.success(), "{tag}: {}", text(&run));
        assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "508912", "{tag} results");
    }
}

#[test]
fn sal_check_rejects_reserved_runtime_names_and_c_keywords() {
    let tmp = TempDir::new("ffi_reserved");
    let reserved = "extern function names starting with `sal_rt_` are reserved for the SAL runtime";
    for (label, src, want) in [
        (
            "secret into a made-up runtime symbol",
            "extern function sal_rt_evil(x: Secret<Int>) returns Int\nfunction f(s: Secret<Int>) returns Int do\n  return sal_rt_evil(s)\nend\n",
            reserved,
        ),
        (
            "pure code calling the runtime printer",
            "extern function sal_rt_io_print_i64(x: Secret<Int>) returns Int\nfunction f(s: Secret<Int>) returns Int do\n  return sal_rt_io_print_i64(s)\nend\n",
            reserved,
        ),
        ("namespaced", "namespace rt\n  extern function sal_rt_list_get(h: Int, i: Int) returns Int\nend\n", reserved),
        ("release without alloc", "extern function sal_rt_pool_drop(handle: Int) returns Int\n", reserved),
        ("C keyword", "extern function register(x: Int64) returns Int64 effects [ffi]\n", "extern function name `register` is a C11 keyword"),
    ] {
        fs::write(tmp.0.join("neg.sal"), src).expect("write neg.sal");
        let out = sal(&tmp.0, &["check", "neg.sal"]);
        assert!(!out.status.success(), "{label}: `sal check` must reject:\n{src}");
        assert!(text(&out).contains(want), "{label}: expected `{want}` in:\n{}", text(&out));
    }
    let allowed = "extern function sal_rt_live_allocations() returns Int\n\
        extern function sal_rt_pool_drop(handle: Int) returns Int effects [alloc]\n\
        function probe() returns Int do\n  return sal_rt_live_allocations()\nend\n";
    fs::write(tmp.0.join("ok.sal"), allowed).expect("write ok.sal");
    let out = sal(&tmp.0, &["check", "ok.sal"]);
    assert!(out.status.success(), "the runtime probe and releases stay declarable: {}", text(&out));
}
