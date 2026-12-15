//! Stress-test wave Lean P2 regressions (`FIR` / Lean extraction precision):
//!
//! * P2-18: a `Secret<T>` local is reported as a `Secret<T>` value, not as an `Own` box;
//! * P2-10: 128-bit `decreases` measures and wide `UInt128` / `Int128` `for` ranges prove
//!   (`2^128` loop measure bound, signed `Int128` range order);
//! * P2-12: `count / 2 >= 0`, array-literal reads (linear in the literal length), the implicit and
//!   an explicit `for` range invariant, a `law` over a proved loop function, `(n as UInt64) * 2`
//!   and `(a + b) % m < m` all prove in the Lean kernel;
//! * P2-13: `--entry` tree-shakes before closure / effect checking, and a false `ensures` is never
//!   reported PROVED without an SMT solver (with or without `--lean`);
//! * V2 App 5 P1-a: `noFault` of a plain `for` max scan over `Array<Int, 4>` proves.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const SECRET: &str = "function keyed(x: Int) returns Int\n  let s = secret(x)\n  let _ = s\n  return 1\nend\n";
const WIDE: &str = "function halve(n: UInt128) returns UInt128\n  ensures result == 0\n  var k = n\n  while k > 0\n    invariant k >= 0\n    decreases k\n    k = k / 2\n  end\n  return k\nend\n\nfunction wideFor(a: UInt128, b: UInt128) returns UInt128\n  ensures result == 0\n  var acc: UInt128 = 0\n  for i in a..b\n    invariant acc == 0\n    acc = acc * 2\n  end\n  return acc\nend\n\nfunction signedFor(a: Int128, b: Int128) returns Int128\n  ensures result == 0\n  var acc: Int128 = 0\n  for i in a..b\n    invariant acc == 0\n    acc = acc * 2\n  end\n  return acc\nend\n";
const DIV2: &str = "function half(count: Int) returns Int\n  requires count >= 0\n  ensures result >= 0\n  return count / 2\nend\n\nfunction halfMul(count: Int) returns Int\n  requires count >= 0\n  ensures result * 2 <= count\n  return count / 2\nend\n\nfunction halfShift(count: Int) returns Int\n  requires count >= 0\n  ensures result >= 0\n  return count >> 1\nend\n\nfunction halfU(count: UInt64) returns UInt64\n  ensures result * 2 <= count\n  return count / 2\nend\n\nfunction midpoint(lo: Int, hi: Int) returns Int\n  requires lo >= 0 and lo <= hi and hi < 1000000\n  ensures result >= lo and result <= hi\n  return lo + (hi - lo) / 2\nend\n";
const LITERALS: &str = "function lit4(i: Int) returns Int\n  requires i >= 0 and i < 4\n  ensures result >= 1 and result <= 10\n  let a = [1, 2, 3, 4]\n  return a[i]\nend\n\nfunction lit8(i: Int) returns Int\n  requires i >= 0 and i < 8\n  ensures result >= 1 and result <= 10\n  let a = [1, 2, 3, 4, 5, 6, 7, 8]\n  return a[i]\nend\n\nfunction lit10(i: Int) returns Int\n  requires i >= 0 and i < 10\n  ensures result >= 1 and result <= 10\n  let a = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]\n  return a[i]\nend\n\nfunction lit16(i: Int) returns Int\n  requires i >= 0 and i < 16\n  ensures result >= 1 and result <= 16\n  let a = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]\n  return a[i]\nend\n";
const FOR_INVARIANTS: &str = "function sumTo(n: Int) returns Int\n  requires n >= 0 and n <= 1000\n  ensures result >= 0\n  var acc = 0\n  for i in 0..n\n    invariant acc >= 0 and acc <= i * 1000\n    acc = acc + i\n  end\n  return acc\nend\n\nfunction sumToExplicit(n: Int) returns Int\n  requires n >= 0 and n <= 1000\n  ensures result >= 0\n  var acc = 0\n  for i in 0..n\n    invariant 0 <= i and i < n\n    invariant acc >= 0 and acc <= i * 1000\n    acc = acc + i\n  end\n  return acc\nend\n\nlaw sumNonneg(n: Int)\n  requires n >= 0 and n <= 1000\n  ensures sumTo(n) >= 0\nend\n";
const WIDENING: &str = "function dbl(n: UInt32) returns UInt64\n  ensures result <= 8589934590\n  return (n as UInt64) * 2\nend\n\nfunction dbl8(n: UInt8) returns UInt64\n  ensures result <= 510\n  return (n as UInt64) * 2\nend\n\nfunction dblInt(n: Int) returns UInt64\n  requires n >= 0 and n <= 1000000\n  ensures result <= 2000000\n  return (n as UInt64) * 2\nend\n\nfunction addMod(a: Int, b: Int, m: Int) returns Int\n  requires m > 0 and m < 1000000 and a >= 0 and a < m and b >= 0 and b < m\n  ensures result >= 0 and result < m\n  return (a + b) % m\nend\n\nfunction addModU(a: UInt64, b: UInt64, m: UInt64) returns UInt64\n  requires m > 0 and m < 1000000 and a < m and b < m\n  ensures result < m\n  return (a + b) % m\nend\n";
const ENTRY: &str = "function pureKernel(x: Int) returns Int\n  requires x >= 0 and x < 1000\n  ensures result == x + 1\n  return x + 1\nend\n\nfunction applyTwice(f: Fn(Int) returns Int, x: Int) returns Int\n  return f(f(x))\nend\n\nfunction pureUser(x: Int) returns Int\n  requires x >= 0 and x < 1000\n  ensures result == x + 2\n  let h = function(v: Int) returns Int do\n    return v + 1\n  end\n  return applyTwice(h, x)\nend\n\nfunction noisy(x: Int) returns Int\n  effects [io]\ndo\n  let g = function(v: Int) returns Int effects [io] do\n    return printInt(v)\n  end\n  return g(g(x))\nend\n";
const FALSE_ENSURES: &str = "function f(x: Int) returns Int\n  ensures result == x + 1\n  return x\nend\n";

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some() || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn write_src(tag: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_stress_lean_p2_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(format!("{tag}.sal"));
    std::fs::write(&path, source).expect("write sal");
    path
}

fn sal(args: &[&str], src: &Path) -> (Output, String) {
    let dir = src.parent().expect("parent");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).arg(src).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal");
    let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

/// The `sal prove` report line of obligation `id` (`""` when absent).
fn verdict<'a>(text: &'a str, id: &str) -> &'a str {
    text.lines().find(|l| l.split_whitespace().any(|w| w == id)).unwrap_or("")
}

/// `source` extracts, and the Lean kernel proves every theorem of it (one per name in `theorems`).
fn kernel_proves(tag: &str, source: &str, theorems: &[&str]) {
    let src = write_src(tag, source);
    let (out, text) = sal(&["emit", "lean"], &src);
    assert!(out.status.success(), "{}", &text[text.len().saturating_sub(3000)..]);
    for t in theorems {
        assert!(text.contains(&format!("theorem «$SalProof».{t} ")), "missing theorem {t}");
    }
    if !lean_available() {
        eprintln!("no Lean toolchain: kernel check skipped");
        return;
    }
    let (out, text) = sal(&["emit", "lean", "--prove=kernel"], &src);
    assert!(out.status.success(), "{}", &text[text.len().saturating_sub(6000)..]);
    assert!(text.contains("proved ") && !text.contains("unproved"), "{text}");
}

#[test]
fn secret_local_is_named_as_secret() {
    let (out, text) = sal(&["emit", "lean"], &write_src("secret", SECRET));
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("`Secret<T>` values") && !text.contains("`Own` boxes"), "{text}");
}

#[test]
fn wide_measures_and_ranges_prove() {
    let src = write_src("wide_text", WIDE);
    let (_, text) = sal(&["emit", "lean"], &src);
    assert!(text.contains("(2^128+1) (2^128)") && !text.contains("2^64+1"), "the loop measure bound must cover 128-bit ranks");
    assert!(text.contains("SalRt.valI128"), "an Int128 range is ordered by value, not by its unsigned bits");
    kernel_proves("wide", WIDE, &["halve.«$total»", "wideFor.«$total»", "signedFor.«$total»"]);
}

#[test]
fn halving_proves() {
    kernel_proves("div2", DIV2, &["half.ensures_0_holds", "halfMul.ensures_0_holds", "halfShift.ensures_0_holds", "halfU.ensures_0_holds", "midpoint.ensures_0_holds"]);
}

#[test]
fn array_literal_reads_prove() {
    kernel_proves("lit", LITERALS, &["lit4.ensures_0_holds", "lit8.ensures_0_holds", "lit10.ensures_0_holds", "lit16.ensures_0_holds"]);
}

#[test]
fn for_range_invariants_and_law_over_loop_prove() {
    kernel_proves("forinv", FOR_INVARIANTS, &["sumTo.«$total»", "sumToExplicit.«$total»", "sumNonneg"]);
    let (_, text) = sal(&["emit", "lean"], &write_src("forinv_text", FOR_INVARIANTS));
    let law = text.split("theorem «$SalProof».sumNonneg ").nth(1).unwrap_or("");
    assert!(law.contains("«$SalProof».sumTo.«$total»"), "the law must cite the loop's proved fact\n{law}");
}

#[test]
fn widening_and_modular_sums_prove() {
    kernel_proves("widen", WIDENING, &["dbl.ensures_0_holds", "dbl8.ensures_0_holds", "dblInt.noFault", "dblInt.ensures_0_holds", "addMod.ensures_0_holds", "addModU.ensures_0_holds"]);
}

#[test]
fn entry_tree_shakes_unrelated_effectful_closures() {
    let src = write_src("entry", ENTRY);
    let (out, text) = sal(&["emit", "lean", "--entry", "pureKernel"], &src);
    assert!(out.status.success(), "{text}");
    assert!(text.contains("-- source: fn `pureKernel`") && !text.contains("noisy"), "{text}");
    let (out, text) = sal(&["prove", "--no-cache", "--entry", "pureKernel"], &src);
    assert!(out.status.success(), "{text}");
    assert!(verdict(&text, "pureKernel#s0").starts_with("PROVED") && !text.contains("noisy"), "{text}");
}

#[test]
fn false_ensures_is_never_proved() {
    let src = write_src("false_ensures", FALSE_ENSURES);
    let (out, text) = sal(&["prove", "--no-cache"], &src);
    assert!(!verdict(&text, "f#s1").is_empty() && !verdict(&text, "f#s1").starts_with("PROVED"), "{text}");
    assert!(out.status.code().is_some(), "{text}");
    let (out, text) = sal(&["emit", "lean"], &src);
    assert!(out.status.success(), "{text}");
    if !lean_available() {
        eprintln!("no Lean toolchain: kernel check skipped");
        return;
    }
    let (_, text) = sal(&["prove", "--no-cache", "--lean"], &src);
    assert!(!verdict(&text, "f#s1").is_empty() && !verdict(&text, "f#s1").starts_with("PROVED"), "{text}");
    assert!(text.contains("proved 0 theorem(s)"), "{text}");
    let (out, text) = sal(&["emit", "lean", "--prove=kernel"], &src);
    assert!(!out.status.success(), "the kernel must reject a false ensures\n{text}");
}

/// V2 App 5 (P1-a): plain `for` scans (no invariant) index in range at every step.
const MAX_SCAN: &str = "function maxNoInit(temps: Array<Int, 4>) returns Int\n  var m = 0\n  for i in 0..4\n    if temps[i] > m\n      m = temps[i]\n    end\n  end\n  return m\nend\n\n\
function firstAbove(xs: Array<Int, 8>, t: Int) returns Int\n  var found = -1\n  for i in 0..8\n    if found < 0 and xs[i] > t\n      found = i\n    end\n  end\n  return found\nend\n";

const MAX_SCAN_OFF_BY_ONE: &str = "function maxShifted(temps: Array<Int, 4>) returns Int\n  var m = 0\n  for i in 0..4\n    if temps[i] > m\n      m = temps[i + 1]\n    end\n  end\n  return m\nend\n";

/// `maxNoInit.noFault` failed with `omega could not prove the goal`: nothing related the loop
/// index to its range. The `forRange_ok` rule now gives every iteration `0 <= i < 4`, while an
/// out-of-range read (`temps[i + 1]` at `i = 3`) still fails the kernel.
#[test]
fn plain_for_max_scan_proves_no_fault() {
    kernel_proves("maxscan", MAX_SCAN, &["maxNoInit.noFault", "firstAbove.noFault"]);
    let (_, text) = sal(&["emit", "lean"], &write_src("maxscan_text", MAX_SCAN));
    assert!(text.contains("theorem «$SalProof».«$vc».forRange_ok ") && !text.contains("sorry"), "{text}");
    if !lean_available() {
        return;
    }
    let (out, text) = sal(&["emit", "lean", "--prove=kernel"], &write_src("maxscan_off", MAX_SCAN_OFF_BY_ONE));
    assert!(!out.status.success() && text.contains("maxShifted.noFault"), "an out-of-range read must not prove\n{text}");
}
