//! W5: nested `arrayGet` / field-of-`arrayGet` reads and read-only element arguments index the
//! backing storage in place (a `getelementptr` chain, no stack temporary, no `llvm.memcpy`),
//! and `arrayGet(a, idx)` skips its array snapshot when `idx` cannot write `a`. Bounds checks
//! keep their source order: an out-of-range outer index traps before the inner index runs
//! (even when that index calls out to C), negative indices trap, and an out-of-range inner
//! index traps, at `-O3` and `-Oz`.

mod common;

use common::{TempDir, check_sal};
use sal_native::aot::link_c_harness_with_libs;
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, emit_module_llvm_ir};
use std::fs;
use std::process::Command;

const SRC: &str = "record P\n  x: Int\n  y: Int\n  tag: Array<Int, 4>\nend\n\
record Grid\n  cells: Array<Array<Int, 32>, 72>\n  n: Int\nend\n\
record Holder\n  g: Grid\n  ps: Array<P, 16>\nend\n\
record Store\n  pageEntries: Array<Array<Int, 32>, 128>\nend\n\
function put(edit store: Store, p: Int, slot: Int, val: Int)\n  arraySet(edit store.pageEntries[p], slot, val)\nend\n\
function putOld(edit store: Store, p: Int, slot: Int, val: Int)\n  var row = arrayGet(store.pageEntries, p)\n  arraySet(edit row, slot, val)\n  arraySet(edit store.pageEntries, p, row)\nend\n\
function putTag(edit ps: Array<P, 16>, i: Int, j: Int)\n  arraySet(edit ps[i].tag, j, 9)\nend\n\
function put3(edit a: Array<Array<Array<Int, 4>, 8>, 8>, i: Int, j: Int, k: Int)\n  arraySet(edit a[i][j], k, 7)\nend\n\
function putOrdered(edit a: Array<Array<Int, 32>, 72>, i: Int, j: Int) effects [ffi]\n  arraySet(edit a[i], c_note(j), 12345)\nend\n\
extern function c_note(k: Int) returns Int effects [ffi]\n\
function sumP(p: P) returns Int\n  return p.x + p.y + arrayGet(p.tag, 3)\nend\n\
function rowSum(r: Array<Int, 32>) returns Int\n  return arrayGet(r, 0) + arrayGet(r, 31)\nend\n\
function get2(a: Array<Array<Int, 32>, 72>, i: Int, j: Int) returns Int\n  return arrayGet(arrayGet(a, i), j)\nend\n\
function get3(a: Array<Array<Array<Int, 4>, 8>, 8>, i: Int, j: Int, k: Int) returns Int\n  return arrayGet(arrayGet(arrayGet(a, i), j), k)\nend\n\
function fieldOf(ps: Array<P, 16>, i: Int) returns Int\n  return arrayGet(ps, i).y\nend\n\
function tagOf(ps: Array<P, 16>, i: Int, j: Int) returns Int\n  return arrayGet(arrayGet(ps, i).tag, j)\nend\n\
function passElem(ps: Array<P, 16>, i: Int) returns Int\n  return sumP(arrayGet(ps, i))\nend\n\
function passRow(h: Holder, i: Int) returns Int\n  return rowSum(arrayGet(h.g.cells, i))\nend\n\
function holderGet(h: Holder, i: Int, j: Int) returns Int\n  return arrayGet(arrayGet(h.g.cells, i), j) + arrayGet(h.ps, j % 16).x\nend\n\
function selfIdx(a: Array<Int, 8>, b: Array<Int, 8>, i: Int) returns Int\n  return arrayGet(a, arrayGet(b, i))\nend\n\
function bump(edit c: Int) returns Int\n  c = c + 1\n  return c\nend\n\
function sideIdx(a: Array<Array<Int, 32>, 72>, i: Int) returns Int\n  var c = i\n  return arrayGet(arrayGet(a, bump(edit c)), bump(edit c))\nend\n\
function ordered(a: Array<Array<Int, 32>, 72>, i: Int, j: Int) returns Int effects [ffi]\n  return arrayGet(arrayGet(a, i), c_note(j))\nend\n";

/// Read paths that must not copy anything.
const ZERO_COPY: [&str; 8] = ["get2", "get3", "fieldOf", "tagOf", "passElem", "passRow", "holderGet", "selfIdx"];

fn memcpy_sizes(ir: &str) -> Vec<String> {
    ir.lines()
        .filter(|l| l.contains("call void @\"llvm.memcpy"))
        .map(|l| l.rsplit("i64 ").next().unwrap_or_default().trim_end_matches(", i1 false)").to_string())
        .collect()
}

#[test]
fn nested_reads_and_element_arguments_emit_no_memcpy() {
    let module = check_sal(SRC);
    let before = emit_module_llvm_ir(&module, Some(&["putOld"])).expect("emit row-copy baseline");
    assert_eq!(memcpy_sizes(&before), ["256", "256", "256"]);
    for entry in ZERO_COPY.into_iter().chain(["put", "putTag", "put3", "putOrdered"]) {
        let ir = emit_module_llvm_ir(&module, Some(&[entry])).unwrap_or_else(|e| panic!("{entry}: {e}"));
        assert!(memcpy_sizes(&ir).is_empty(), "{entry}: expected zero `llvm.memcpy`:\n{ir}");
    }
    // An index that edits another local no longer snapshots the 18 KiB outer array. A nested
    // array read ahead of an effectful index keeps its 256-byte row snapshot: its bounds check
    // must run before the index on every backend (C operand order is unspecified).
    for entry in ["sideIdx", "ordered"] {
        let ir = emit_module_llvm_ir(&module, Some(&[entry])).unwrap_or_else(|e| panic!("{entry}: {e}"));
        assert_eq!(memcpy_sizes(&ir), ["256"], "{entry}:\n{ir}");
    }
}

const HOST_C: &str = r#"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
extern int64_t get2(const int64_t *, int64_t, int64_t), get3(const int64_t *, int64_t, int64_t, int64_t);
extern int64_t selfIdx(const int64_t *, const int64_t *, int64_t), sideIdx(const int64_t *, int64_t);
extern int64_t ordered(const int64_t *, int64_t, int64_t);
extern void putOrdered(int64_t *, int64_t, int64_t);
static int64_t grid[72 * 32], cube[8 * 8 * 4];
int64_t c_note(int64_t k) { if (write(1, "note\n", 5) < 0) _Exit(98); return k; }
static void on_trap(int sig) { for (int i = 0; i < 72 * 32; i++) if (grid[i] != i) _Exit(97); _Exit(128 + sig); }
int main(int argc, char **argv) {
  signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGTRAP, on_trap);
  for (int i = 0; i < 72 * 32; i++) grid[i] = i;
  for (int i = 0; i < 8 * 8 * 4; i++) cube[i] = 7 * i;
  int64_t a[8] = {70, 71, 72, 73, 74, 75, 76, 77}, b[8] = {7, 6, 5, 4, 3, 2, 1, 0};
  int64_t r = 0;
  switch (argc > 1 ? atoi(argv[1]) : 0) {
    case 0: printf("%lld %lld %lld %lld %lld\n", (long long)get2(grid, 71, 31), (long long)get3(cube, 7, 7, 3),
                   (long long)selfIdx(a, b, 2), (long long)sideIdx(grid, 3), (long long)ordered(grid, 2, 5)); return 0;
    case 1: r = get2(grid, 72, 0); break;
    case 2: r = get2(grid, 72, 99); break;
    case 3: r = get2(grid, -1, 0); break;
    case 4: r = get2(grid, 0, -1); break;
    case 5: r = get2(grid, 0, 32); break;
    case 6: r = get3(cube, 0, 8, 0); break;
    case 7: r = ordered(grid, 72, 0); break;
    case 8: r = ordered(grid, 0, 32); break;
    case 10: putOrdered(grid, 72, 0); break;
    case 11: putOrdered(grid, 0, 32); break;
    case 12: putOrdered(grid, 71, 31); return grid[71 * 32 + 31] == 12345 ? 0 : 96;
    case 13: putOrdered(grid, -1, 0); break;
    case 9: r = selfIdx(a, b, 8); break;
  }
  printf("%lld\n", (long long)r);
  return 0;
}
"#;

#[test]
fn bounds_checks_trap_in_source_order_at_o3_and_oz() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang");
        return;
    }
    let module = check_sal(SRC);
    let dir = TempDir::new("zerocopy_index");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() })
            .unwrap_or_else(|e| panic!("{opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[], &[], HOST_C, &exe).unwrap_or_else(|e| panic!("{opt:?}: link: {e}"));
        let run = |k: &str| Command::new(&exe).arg(k).output().expect("run harness");
        let ok = run("0");
        assert!(ok.status.success(), "{opt:?}: {:?}", ok.status);
        // get2(71, 31) = 71*32+31; get3 = 7*(7*32+7*4+3); selfIdx: a[b[2]] = a[5]; sideIdx(3):
        // grid[4][5]; ordered(2, 5) logs the note, then reads grid[2][5].
        assert_eq!(String::from_utf8_lossy(&ok.stdout), format!("note\n{} {} 75 {} {}\n", 71 * 32 + 31, 7 * (7 * 32 + 7 * 4 + 3), 4 * 32 + 5, 2 * 32 + 5), "{opt:?}");
        assert!(run("12").status.success());
        for case in ["10", "11", "13", "1", "2", "3", "4", "5", "6", "7", "8", "9"] {
            let out = run(case);
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert!(out.status.code().is_none_or(|c| c >= 128), "{opt:?} case {case}: must trap, got {:?} printing {stdout}", out.status);
            // The outer (inner-array) bounds check runs before the index that calls out to C.
            assert_eq!(stdout, if matches!(case, "8" | "11") { "note\n" } else { "" }, "{opt:?} case {case}: trap order");
        }
    }
}
