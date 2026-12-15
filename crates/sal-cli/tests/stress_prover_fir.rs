//! Stress-test wave 6 regressions (prover / `FIR` / Lean fail-open and stack depth):
//!
//! * P0-21a: one item reaching a type `FIR` cannot represent (a record holding a `List`, an
//!   `edit` record with a `Decimal`, `Option<Id<T>>`) is skipped alone; every unrelated function
//!   and law of the module is still proved or refuted (a false law is never silently skipped);
//! * P0-21b: `proof lean <thm>` is a real theorem whose proof is exactly `<thm>`, so the Lean
//!   kernel rejects a companion that does not prove the law's own statement;
//! * P1-23: thousands of sequential `if` statements lower to `FIR`, print as Lean and go through
//!   `sal prove` without overflowing the Rust stack;
//! * P2-09: a self-recursive function fails closed in `sal emit lean` (no `Unknown identifier`);
//! * P2-11: `emit lean --prove --allow-unproved` keeps every theorem Lean proves and demotes only
//!   the failing ones (and leaves out what cannot be extracted instead of failing the module).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const CONTAINER_RECORD: &str = "record Inner\n  xs: List<Int>\nend\n\nfunction size(i: Inner) returns Int\n  return listLength(i.xs)\nend\n\nfunction twice(i: Inner) returns Int\n  return size(i) * 2\nend\n\nlaw alwaysSmall(a: UInt8)\n  ensures a < 200\nend\n\nfunction bump(x: Int) returns Int\n  return x + 1\nend\n";
const DECIMAL_EDIT: &str = "record Journal\n  notional: Decimal\n  count: Int64\nend\n\nfunction bump(edit j: Journal) returns Int64\n  j.count = j.count + 1\n  return j.count\nend\n\nlaw bogus(a: Int32)\n  ensures a + 0 == a + 1\nend\n";
const OPTION_ID: &str = "record Node\n  next: Option<Id<Node>>\nend\n\nfunction detached() returns Node\n  return Node(next: None)\nend\n\nfunction twice(x: Int) returns Int\n  requires x >= 0 and x <= 1000\n  ensures result == x + x\n  return x * 2\nend\n";
const FALSE_COMPANION: &str = "law falseViaForeignTheorem(a: UInt8)\n  ensures a < 3\n  proof lean Nat.add_comm\nend\n";
const SELF_RECURSION: &str = "function countdown(n: Int) returns Int\n  requires n >= 0\n  ensures result == 0\ndo\n  if n == 0\n    return 0\n  end\n  return countdown(n - 1)\nend\n";
const PARTIAL_PROOFS: &str = "function frameSize(len: Int) returns Int\n  requires len >= 0 and len <= 65535\n  ensures result == len + 8\n  return len + 8\nend\n\nfunction crcMask(c: UInt32) returns UInt32\n  ensures result == 0 or result == 0xEDB88320\n  return wrappingSub(0, c & 1) & 0xEDB88320\nend\n";

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some() || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn write_src(tag: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_stress_prover_fir_{tag}_{}", std::process::id()));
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

fn skipped(text: &str) -> Vec<&str> {
    text.lines().filter_map(|l| l.strip_prefix("SKIPPED")).filter_map(|l| l.split(':').next()).map(str::trim).collect()
}

#[test]
fn container_record_skips_only_its_users() {
    let (out, text) = sal(&["prove", "--no-cache"], &write_src("container", CONTAINER_RECORD));
    assert_eq!(skipped(&text), ["size", "twice"], "{text}");
    assert!(verdict(&text, "alwaysSmall#s0").starts_with("REFUTED"), "{text}");
    assert!(!verdict(&text, "bump#s0").is_empty(), "{text}");
    assert!(!out.status.success(), "a refuted law must fail the run\n{text}");
}

#[test]
fn decimal_edit_record_skips_only_its_users() {
    let (out, text) = sal(&["prove", "--no-cache"], &write_src("decimal", DECIMAL_EDIT));
    assert_eq!(skipped(&text), ["bump"], "{text}");
    assert!(text.lines().any(|l| l.starts_with("REFUTED") && l.contains("bogus#s")), "{text}");
    assert!(!out.status.success(), "{text}");
}

#[test]
fn option_id_record_skips_only_its_users() {
    let (_, text) = sal(&["prove", "--no-cache"], &write_src("option_id", OPTION_ID));
    assert_eq!(skipped(&text), ["detached"], "{text}");
    assert!(verdict(&text, "twice#s0").starts_with("PROVED"), "{text}");
    assert!(!verdict(&text, "twice#s2").is_empty(), "{text}");
}

#[test]
fn companion_theorem_must_prove_the_law() {
    let src = write_src("companion", FALSE_COMPANION);
    let (out, text) = sal(&["emit", "lean"], &src);
    assert!(out.status.success(), "{text}");
    assert!(text.contains("theorem «$SalProof».falseViaForeignTheorem (a : UInt8)") && text.contains("exact Nat.add_comm"), "{text}");
    assert!(!text.contains("_obligation") && !text.contains("sorry"), "{text}");
    if !lean_available() {
        eprintln!("no Lean toolchain: kernel check skipped");
        return;
    }
    let (out, text) = sal(&["emit", "lean", "--prove=kernel"], &src);
    assert!(!out.status.success(), "a false law with an unrelated companion must not prove\n{text}");
    assert!(text.contains("falseViaForeignTheorem"), "{text}");
}

#[test]
fn companion_theorem_that_proves_the_law_is_kernel_checked() {
    let src = write_src("rfl", "law onePlusOne(a: Bool)\n  requires a\n  ensures 1 + 1 == 2\n  proof lean rfl\nend\n");
    let (out, text) = sal(&["emit", "lean"], &src);
    assert!(out.status.success() && text.contains("first | exact rfl | (apply rfl <;> assumption)"), "{text}");
    if !lean_available() {
        eprintln!("no Lean toolchain: kernel check skipped");
        return;
    }
    let (out, text) = sal(&["emit", "lean", "--prove=kernel"], &src);
    assert!(out.status.success() && text.contains("proved 1 theorem(s)"), "{text}");
}

#[test]
fn companion_name_cannot_smuggle_sorry() {
    let (out, text) = sal(&["emit", "lean"], &write_src("sorry", &FALSE_COMPANION.replace("Nat.add_comm", "sorry")));
    assert!(!out.status.success() && text.contains("companion theorem name"), "{text}");
}

#[test]
fn self_recursion_fails_closed() {
    let (out, text) = sal(&["emit", "lean"], &write_src("selfrec", SELF_RECURSION));
    assert!(!out.status.success() && text.contains("recursive function `countdown`"), "{text}");
    assert!(!text.contains("_root_"), "{text}");
}

/// `count` sequential `if` statements assigning one local (a join per statement).
fn sequential_ifs(count: usize) -> String {
    let mut s = String::from("function f(x: Int) returns Int\n  var a = x\n");
    for _ in 0..count {
        s.push_str("  if a > 0\n    a = a - 1\n  end\n");
    }
    s.push_str("  return a\nend\n");
    s
}

/// V2 App 1 (P1): `sal prove` (Tier 0 included, and `--solver rust`) aborted with a Rust stack
/// overflow from about 3,000 sequential `if`s; 4,000 now prove cleanly (exit 0).
#[test]
fn thousands_of_sequential_ifs_do_not_overflow() {
    let src = write_src("seq", &sequential_ifs(4000));
    let (out, text) = sal(&["emit", "lean"], &src);
    assert!(out.status.success(), "{}", &text[text.len().saturating_sub(2000)..]);
    assert!(text.contains("-- source: fn `f`"), "no definition of `f`");
    for args in [&["prove", "--no-cache"][..], &["prove", "--no-cache", "--solver", "rust"]] {
        let (out, text) = sal(args, &src);
        let tail = &text[text.len().saturating_sub(2000)..];
        assert!(out.status.code().is_some(), "{args:?} died from a signal\n{tail}");
        assert!(out.status.success() && text.contains("prove:"), "{args:?}\n{tail}");
    }
}

#[test]
fn allow_unproved_keeps_proved_theorems() {
    if !lean_available() {
        eprintln!("no Lean toolchain: skipped");
        return;
    }
    let (out, text) = sal(&["emit", "lean", "--prove=kernel", "--allow-unproved"], &write_src("partial", PARTIAL_PROOFS));
    assert!(out.status.success(), "{text}");
    assert!(text.contains("proved 2 theorem(s)"), "frameSize's theorems must stay proved\n{text}");
    assert!(text.contains("unproved obligations: 1") && text.contains("crcMask.ensures_0_holds_obligation"), "{text}");
}

#[test]
fn allow_unproved_leaves_out_unextractable_items() {
    let src = format!("{OPTION_ID}\nfunction plus(a: Int32) returns Int32\n  requires a < 100\n  return a + 1\nend\n");
    let (out, text) = sal(&["emit", "lean", "--allow-unproved"], &write_src("partial_fir", &src));
    assert!(out.status.success(), "{text}");
    assert!(text.contains("left 1 item(s) out of the extraction: detached"), "{text}");
    assert!(text.contains("-- source: fn `twice`") && text.contains("-- source: fn `plus`"), "{text}");
    let (out, text) = sal(&["emit", "lean"], &write_src("strict_fir", &src));
    assert!(!out.status.success() && text.contains("Id"), "without --allow-unproved the module still fails closed\n{text}");
}
