//! `sal build -g` / `sal emit llvm -g` (SAL 1.1.4 Track D2): the DWARF line table names the
//! source files and lines, a trapping `-g` binary prints `fn@file:line:col: <fault>` before it
//! aborts (also for bounds traps, direct-ownership functions and lifted closures), and without
//! `-g` the object has no debug sections and the IR has no debug metadata.

#![cfg(unix)]

use sal_codegen::aot::link_c_harness;
use sal_codegen::llvm::find_clang;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const TRAP_SAL: &str = "\
function addOne(x: Int) returns Int
  let y = x + 1
  return y
end
function ratio(a: Int, b: Int) returns Int
  let q = a / b
  return q
end
function half(n: Int) returns Int
  requires n >= 0
  return n / 2
end
";

/// A second file: its lines are reported relative to itself, not to the joined projection.
const MORE_SAL: &str = "\
function twice(x: Int) returns Int
  let d = x * 2
  return d
end
";

const DRIVER_C: &str = r#"
#include <stdint.h>
#include <string.h>
int64_t addOne(int64_t);
int64_t ratio(int64_t, int64_t);
int64_t half(int64_t);
int64_t twice(int64_t);
int main(int argc, char **argv) {
  const char *w = argc > 1 ? argv[1] : "";
  if (!strcmp(w, "add")) return (int)addOne(INT64_MAX);
  if (!strcmp(w, "div")) return (int)ratio(1, 0);
  if (!strcmp(w, "half")) return (int)half(-1);
  if (!strcmp(w, "twice")) return (int)twice(INT64_MAX);
  return addOne(1) + ratio(6, 3) + half(4) + twice(1) == 8 ? 0 : 1;
}
"#;

/// Red-team regressions: an array bounds trap, a trap in a direct-ownership (`List` local)
/// function, and a trap inside a lifted closure.
const EXTRA_SAL: &str = "\
function pick(i: Int) returns Int
  let a = [10, 20, 30, i]
  return arrayGet(a, i)
end
function listBump(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, n)
  let v = listGet(xs, 0) + 1
  listDrop(xs)
  return v
end
function viaClosure(n: Int) returns Int
  let bump = function(x: Int) returns Int do
    let y = x * 2
    return y
  end
  return bump(n)
end
";

const EXTRA_DRIVER_C: &str = r#"
#include <stdint.h>
#include <string.h>
int64_t pick(int64_t);
int64_t listBump(int64_t);
int64_t viaClosure(int64_t);
int main(int argc, char **argv) {
  const char *w = argc > 1 ? argv[1] : "";
  if (!strcmp(w, "bounds")) return (int)pick(7);
  if (!strcmp(w, "own")) return (int)listBump(INT64_MAX);
  if (!strcmp(w, "closure")) return (int)viaClosure(INT64_MAX);
  return pick(3) + listBump(1) + viaClosure(2) == 9 ? 0 : 1;
}
"#;

fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_debug_g_{label}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn run(dir: &Path, program: &Path, args: &[&str]) -> Output {
    Command::new(program).current_dir(dir).args(args).output().unwrap_or_else(|e| panic!("{}: {e}", program.display()))
}

fn ok(dir: &Path, program: &Path, args: &[&str]) -> String {
    let out = run(dir, program, args);
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "{} {args:?}\n{text}\n{}", program.display(), String::from_utf8_lossy(&out.stderr));
    text
}

fn sal() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_sal"))
}

/// `sal build <flags> -o <obj>` in `dir`, then link with the C driver (`cc`) into `<obj>.bin`.
fn build_and_link(dir: &Path, flags: &[&str], obj: &str) -> (Vec<u8>, PathBuf) {
    let mut args = vec!["build"];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["more.sal", "trap.sal", "-o", obj]);
    ok(dir, sal(), &args);
    let exe = dir.join(format!("{obj}.bin"));
    link_c_harness(&dir.join(obj), DRIVER_C, &exe).unwrap_or_else(|e| panic!("link {obj}: {e}"));
    (std::fs::read(dir.join(obj)).expect("object"), exe)
}

/// Sum of the `.text*` section sizes of an ELF64 little-endian relocatable object.
fn elf_text_bytes(obj: &[u8]) -> u64 {
    let word = |at: usize, n: usize| obj[at..at + n].iter().rev().fold(0u64, |acc, &b| (acc << 8) | u64::from(b));
    let idx = |v: u64| usize::try_from(v).expect("ELF offset");
    let (shoff, entsize, count, strndx) = (idx(word(0x28, 8)), idx(word(0x3A, 2)), idx(word(0x3C, 2)), idx(word(0x3E, 2)));
    let header = |i: usize| shoff + i * entsize;
    let names = idx(word(header(strndx) + 0x18, 8));
    (0..count)
        .filter(|&i| obj[names + idx(word(header(i), 4))..].starts_with(b".text"))
        .map(|i| word(header(i) + 0x20, 8))
        .sum()
}

/// Candidate `llvm-dwarfdump` binaries: `PATH`, next to clang, and `/usr/lib/llvm*/bin`.
fn dwarfdumps() -> Vec<PathBuf> {
    let mut dumpers: Vec<PathBuf> = vec!["llvm-dwarfdump".into()];
    if let Some(bin) = find_clang().and_then(|c| c.canonicalize().ok()).and_then(|c| c.parent().map(Path::to_path_buf)) {
        dumpers.push(bin.join("llvm-dwarfdump"));
    }
    let llvm_dirs = std::fs::read_dir("/usr/lib").into_iter().flatten().flatten().map(|e| e.path());
    dumpers.extend(llvm_dirs.filter(|p| p.to_string_lossy().contains("llvm")).map(|p| p.join("bin/llvm-dwarfdump")));
    dumpers
}

/// The decoded DWARF line table of `obj`, from the first tool that can print one.
fn dwarf_line_table(dir: &Path, obj: &str) -> Option<String> {
    let mut tools: Vec<(PathBuf, &str)> = dwarfdumps().into_iter().map(|p| (p, "--debug-line")).collect();
    tools.extend([("objdump".into(), "--dwarf=decodedline"), ("readelf".into(), "--debug-dump=decodedline")]);
    tools.into_iter().find_map(|(tool, flag)| {
        let out = Command::new(&tool).current_dir(dir).args([flag, obj]).output().ok()?;
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        (out.status.success() && text.contains("trap.sal")).then(|| {
            eprintln!("DWARF line table via {}", tool.display());
            text
        })
    })
}

/// `true` if some row of a decoded line table (`llvm-dwarfdump`, `objdump` or `readelf`) has
/// source line `line` in its second column.
fn has_line(table: &str, line: u32) -> bool {
    table.lines().any(|row| row.split_whitespace().nth(1) == Some(line.to_string().as_str()))
}

#[test]
fn g_builds_locate_traps_and_carry_dwarf_lines() {
    if find_clang().is_none() {
        eprintln!("skipping -g gate: no clang");
        return;
    }
    let dir = temp_dir("gate");
    for (name, text) in [("trap.sal", TRAP_SAL), ("more.sal", MORE_SAL)] {
        std::fs::write(dir.join(name), text).expect("write source");
    }
    for (flag, tag) in [("--release", "o3"), ("--size", "oz")] {
        let (plain, plain_exe) = build_and_link(&dir, &[flag], &format!("plain_{tag}.o"));
        let (debug, debug_exe) = build_and_link(&dir, &[flag, "-g"], &format!("debug_{tag}.o"));
        let has = |obj: &[u8], s: &[u8]| obj.windows(s.len()).any(|w| w == s);
        assert!(!has(&plain, b"debug_info") && !has(&plain, b"debug_line"), "{tag}: non -g object carries debug sections");
        assert!(has(&debug, b"debug_info") && has(&debug, b"debug_line"), "{tag}: -g object lacks DWARF sections");
        for exe in [&plain_exe, &debug_exe] {
            assert!(run(&dir, exe, &[]).status.success(), "{tag}: {} wrong result", exe.display());
        }
        let cases = [
            ("add", "addOne@trap.sal:2:3: overflow\n"),
            ("div", "ratio@trap.sal:6:3: division by zero\n"),
            ("half", "half@trap.sal:10:3: contract violated\n"),
            ("twice", "twice@more.sal:2:3: overflow\n"),
        ];
        for (arg, message) in cases {
            let located = run(&dir, &debug_exe, &[arg]);
            assert_eq!(located.status.signal(), Some(6), "{tag} {arg}: -g trap must abort");
            assert_eq!(String::from_utf8_lossy(&located.stderr), message, "{tag} {arg}");
            let silent = run(&dir, &plain_exe, &[arg]);
            assert_eq!(silent.status.signal(), Some(6), "{tag} {arg}: trap must abort");
            assert!(silent.stderr.is_empty(), "{tag} {arg}: non -g trap must stay silent");
        }
        if cfg!(target_os = "linux") {
            let (plain_text, debug_text) = (elf_text_bytes(&plain), elf_text_bytes(&debug));
            eprintln!("{tag}: .text {plain_text} B without -g, {debug_text} B with -g (+{} B)", debug_text.saturating_sub(plain_text));
            // Spec budget: the located stub and per-site `(code, site)` calls add at most 64 bytes
            // (measured on x86-64 Linux, clang 18: +59 B at -O3, +53 B at -Oz).
            assert!(debug_text <= plain_text + 64, "{tag}: -g .text grew {plain_text} -> {debug_text}");
        }
        let Some(table) = dwarf_line_table(&dir, &format!("debug_{tag}.o")) else {
            eprintln!("skipping DWARF line-table dump: no llvm-dwarfdump / objdump / readelf");
            continue;
        };
        assert!(table.contains("more.sal"), "{tag}: {table}");
        for line in [2, 6, 10] {
            assert!(has_line(&table, line), "{tag}: line {line} missing from\n{table}");
        }
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

#[test]
fn emit_llvm_g_adds_metadata_only_when_asked() {
    let dir = temp_dir("emit");
    std::fs::write(dir.join("trap.sal"), TRAP_SAL).expect("write source");
    let plain = ok(&dir, sal(), &["emit", "llvm", "trap.sal"]);
    let debug = ok(&dir, sal(), &["emit", "llvm", "-g", "trap.sal"]);
    for absent in ["!dbg", "DICompileUnit", "@.sal.sites", "; dbg"] {
        assert!(!plain.contains(absent), "non -g IR contains `{absent}`");
    }
    assert!(plain.contains("define internal void @.sal.trap(i32 %code) cold noreturn nounwind {"), "{plain}");
    for present in [
        "!llvm.dbg.cu = !{",
        "distinct !DICompileUnit(language: DW_LANG_C11",
        "producer: \"sal 1.1.4\", isOptimized: true, runtimeVersion: 0, emissionKind: FullDebug)",
        "!{i32 7, !\"Dwarf Version\", i32 5}",
        "!{i32 2, !\"Debug Info Version\", i32 3}",
        "distinct !DISubprogram(name: \"addOne\", linkageName: \"addOne\"",
        "spFlags: DISPFlagDefinition | DISPFlagOptimized",
        "!DIFile(filename: \"trap.sal\"",
        "!DILocation(line: 2, column: 3",
        "define internal void @.sal.trap(i32 %code, i32 %site)",
        "@.sal.sites = private unnamed_addr constant [",
    ] {
        assert!(debug.contains(present), "-g IR lacks `{present}`:\n{debug}");
    }
    assert!(!debug.contains("; dbg"), "markers must not leak");
    assert!(debug.lines().filter(|l| l.contains("call ")).all(|l| l.contains("!dbg") || l.starts_with("  call void @abort()") || l.contains("@write(")), "{debug}");
    if let Some(clang) = find_clang() {
        std::fs::write(dir.join("g.ll"), &debug).expect("write IR");
        ok(&dir, &clang, &["-x", "ir", "-c", "-O3", "-g", "g.ll", "-o", "g.o"]);
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

/// `t_bounds`, `t_list_own`, `t_closure`: an array bounds trap says `index out of bounds`; a
/// function rewritten by direct ownership keeps its statement line (not its declaration line);
/// a trap inside a lifted closure names its real `file:line:col`, and the DWARF verifies.
#[test]
fn g_locates_bounds_direct_ownership_and_closure_traps() {
    if find_clang().is_none() {
        eprintln!("skipping -g red-team gate: no clang");
        return;
    }
    let dir = temp_dir("extra");
    std::fs::write(dir.join("extra.sal"), EXTRA_SAL).expect("write source");
    let cases = [
        ("bounds", "pick@extra.sal:3:3: index out of bounds\n"),
        ("own", "listBump@extra.sal:8:3: overflow\n"),
        ("closure", "__sal_closure_0@extra.sal:14:5: overflow\n"),
    ];
    for (flag, tag) in [("--release", "o3"), ("--size", "oz")] {
        let obj = format!("extra_{tag}.o");
        ok(&dir, sal(), &["build", flag, "-g", "extra.sal", "-o", obj.as_str()]);
        let exe = dir.join(format!("{obj}.bin"));
        link_c_harness(&dir.join(&obj), EXTRA_DRIVER_C, &exe).unwrap_or_else(|e| panic!("link {obj}: {e}"));
        assert!(run(&dir, &exe, &[]).status.success(), "{tag}: wrong result");
        for (arg, message) in cases {
            let located = run(&dir, &exe, &[arg]);
            assert_eq!(located.status.signal(), Some(6), "{tag} {arg}: -g trap must abort");
            assert_eq!(String::from_utf8_lossy(&located.stderr), message, "{tag} {arg}");
        }
        let verified = dwarfdumps().into_iter().find_map(|tool| Command::new(tool).current_dir(&dir).args(["--verify", obj.as_str()]).output().ok());
        match verified {
            Some(out) => assert!(out.status.success(), "{tag}: llvm-dwarfdump --verify failed:\n{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)),
            None => eprintln!("skipping DWARF verification: no llvm-dwarfdump"),
        }
    }
    let ir = ok(&dir, sal(), &["emit", "llvm", "-g", "extra.sal"]);
    for present in ["distinct !DISubprogram(name: \"__sal_closure_0\"", "distinct !DISubprogram(name: \"listBump\""] {
        assert!(ir.contains(present), "-g IR lacks `{present}`:\n{ir}");
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

/// P2-01: one loop `invariant` / `decreases` clause used to strip the statement lines of every
/// function in the module (traps then named the declaration line).
const LOOPS_SAL: &str = "\
function w(n: Int) returns Int
  var k = 0
  while k < n
    invariant k <= n
    k = k + 1
  end
  return k
end
function countdown(n: Int) returns Int
  var i = n
  while i > 0
    decreases i
    i = i - 1
  end
  return i
end
function zzTrap(k: Int) returns Int
  let a = k + 1
  assertEq(a, 5)
  return a
end
";

const LOOPS_DRIVER_C: &str = r"
#include <stdint.h>
int64_t w(int64_t);
int64_t countdown(int64_t);
int64_t zzTrap(int64_t);
int main(int argc, char **argv) {
  (void)argv;
  if (argc > 1) return (int)zzTrap(3);
  return w(5) == 5 && countdown(4) == 0 && zzTrap(4) == 5 ? 0 : 1;
}
";

#[test]
fn g_keeps_statement_lines_next_to_loop_clauses() {
    if find_clang().is_none() {
        eprintln!("skipping -g loop-clause gate: no clang");
        return;
    }
    let dir = temp_dir("loops");
    std::fs::write(dir.join("loops_trap.sal"), LOOPS_SAL).expect("write source");
    for (flag, tag) in [("--release", "o3"), ("--size", "oz")] {
        let obj = format!("loops_{tag}.o");
        ok(&dir, sal(), &["build", flag, "-g", "loops_trap.sal", "-o", obj.as_str()]);
        let exe = dir.join(format!("{obj}.bin"));
        link_c_harness(&dir.join(&obj), LOOPS_DRIVER_C, &exe).unwrap_or_else(|e| panic!("link {obj}: {e}"));
        assert!(run(&dir, &exe, &[]).status.success(), "{tag}: wrong result");
        let located = run(&dir, &exe, &["trap"]);
        assert_eq!(located.status.signal(), Some(6), "{tag}: -g trap must abort");
        assert_eq!(String::from_utf8_lossy(&located.stderr), "zzTrap@loops_trap.sal:19:3: assertion failed\n", "{tag}");
        let Some(table) = dwarf_line_table(&dir, &obj) else {
            eprintln!("skipping DWARF line-table dump: no llvm-dwarfdump / objdump / readelf");
            continue;
        };
        for line in [5, 13, 18, 19] {
            assert!(has_line(&table, line), "{tag}: line {line} missing from\n{table}");
        }
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

/// P2-04: `sal test` used to report every failed `assert` / `assertEq` / `requires` as a
/// "checked arithmetic, conversion, or division trap".
#[test]
fn sal_test_names_assertion_and_contract_traps() {
    let dir = temp_dir("labels");
    let src = "function f(x: Int) returns Int\n  requires x > 100\n  return x\nend\n\
               test \"assert\"\n  assert(false)\nend\n\
               test \"assertEq\"\n  assertEq(1, 2)\nend\n\
               test \"requires\"\n  assertEq(f(3), 3)\nend\n";
    std::fs::write(dir.join("labels.sal"), src).expect("write source");
    let out = run(&dir, sal(), &["test", "labels.sal"]);
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(!out.status.success(), "failing tests must fail:\n{text}");
    let fail = |name: &str| text.lines().find(|l| l.contains("FAIL") && l.contains(&format!(" {name}:"))).unwrap_or_default().to_string();
    for (name, label) in [("assert", "assertion failed"), ("assertEq", "assertion failed"), ("requires", "contract violated")] {
        assert!(fail(name).ends_with(label) || fail(name).contains(&format!(": {label}")), "{name}: want `{label}`:\n{text}");
    }
    assert!(!text.contains("checked arithmetic"), "{text}");
    std::fs::remove_dir_all(&dir).expect("cleanup");
}

/// Final audit P1-A1: scope-exit releases (an overwritten local, a hoisted `stringConcat`, a
/// block exit) add statements after the debug map numbered the body; traps after them must
/// still name the trapping statement's own line.
const RELEASE_SAL: &str = "\
function overwrite(a: Int, b: Int) returns Int effects [alloc]
  var xs: List<Int> = listNew()
  listPush(xs, a)
  xs = listNew()
  let c = a + b
  return c + listLength(xs)
end
function hoisted(a: Int, b: Int) returns Int effects [alloc]
  let n = stringLength(stringConcat(\"x\", \"y\"))
  let c = a + b
  return c + n
end
function blockExit(a: Int, b: Int) returns Int effects [alloc]
  if a > 0
    let ys: List<Int> = listNew()
    listPush(ys, a)
  end
  let c = a + b
  return c
end
";

const RELEASE_DRIVER_C: &str = r#"
#include <stdint.h>
#include <string.h>
int64_t overwrite(int64_t, int64_t), hoisted(int64_t, int64_t), blockExit(int64_t, int64_t);
int main(int argc, char **argv) {
  const char *w = argc > 1 ? argv[1] : "";
  if (!strcmp(w, "overwrite")) return (int)overwrite(INT64_MAX, 1);
  if (!strcmp(w, "hoisted")) return (int)hoisted(INT64_MAX, 1);
  if (!strcmp(w, "exit")) return (int)blockExit(INT64_MAX, 1);
  return overwrite(1, 2) + hoisted(1, 2) + blockExit(1, 2) == 11 ? 0 : 1;
}
"#;

#[test]
fn g_lines_survive_scope_release_statements() {
    if find_clang().is_none() {
        eprintln!("skipping -g release-line gate: no clang");
        return;
    }
    let dir = temp_dir("release");
    std::fs::write(dir.join("rel.sal"), RELEASE_SAL).expect("write source");
    for (flag, tag) in [("--release", "o3"), ("--size", "oz")] {
        let obj = format!("rel_{tag}.o");
        ok(&dir, sal(), &["build", flag, "-g", "rel.sal", "-o", obj.as_str()]);
        let exe = dir.join(format!("{obj}.bin"));
        link_c_harness(&dir.join(&obj), RELEASE_DRIVER_C, &exe).unwrap_or_else(|e| panic!("link {obj}: {e}"));
        assert!(run(&dir, &exe, &[]).status.success(), "{tag}: wrong result");
        for (case, want) in [("overwrite", "overwrite@rel.sal:5:3"), ("hoisted", "hoisted@rel.sal:10:3"), ("exit", "blockExit@rel.sal:18:3")] {
            let out = run(&dir, &exe, &[case]);
            assert_eq!(out.status.signal(), Some(6), "{tag} {case}: -g trap must abort");
            assert_eq!(String::from_utf8_lossy(&out.stderr), format!("{want}: overflow\n"), "{tag} {case}");
        }
        if let Some(table) = dwarf_line_table(&dir, &obj) {
            for line in [5, 10, 18] {
                assert!(has_line(&table, line), "{tag}: line {line} missing from\n{table}");
            }
        }
    }
    std::fs::remove_dir_all(&dir).expect("cleanup");
}
