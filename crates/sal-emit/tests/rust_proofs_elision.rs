//! `sal emit rust --proofs` (Wave 1E): certified sites of the shared `sal_mir::elide` seam print
//! unchecked Rust (`wrapping_*`, plain `as`, direct indexing, no contract `sal_trap`), while
//! unproved sibling sites, stale or forged facts, and SMT-only facts keep every check. When a
//! `rustc` is available, the unproved and the proved sources are compiled and run: their outputs
//! must be bit-identical on valid inputs and an unproved overflow must still trap.

#[path = "../../sal-prove/tests/common/missing_tools.rs"]
mod missing_tools;

use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_emit::{EmitProofs, EmitTarget, RustProvedEmit, emit_module, emit_module_with_proofs, emit_rust_with_proofs};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{ObligationSite, SitePart, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Every function below is trap-free under its `requires`, except `sib`'s `s + b`.
const SRC: &str = "\
function scale(x: Int32) returns Int32\n  effects none\n  requires x >= 0 and x <= 1000\ndo\n  let y = x * 3\n  let z = y - 7\n  return z / 2 + z % 5\nend\n\
function bits(x: UInt32, k: Int32) returns UInt32\n  effects none\n  requires k >= 0 and k < 32\ndo\n  let c = k as UInt32\n  return (x >> c) ^ rotateLeft(x, c)\nend\n\
function narrow(x: Int64) returns Int16\n  effects none\n  requires x >= -1000 and x <= 1000\ndo\n  return x as Int16\nend\n\
function flip(x: Int32) returns Int32\n  effects none\n  requires x > -1000\ndo\n  return -x\nend\n\
function pick(i: Int) returns Int\n  effects none\n  requires i >= 0 and i < 4\ndo\n  var xs: Array<Int, 4> = [10, 20, 30, 40]\n  arraySet(edit xs, i, 5)\n  return xs[i] + arrayGet(xs, 3 - i)\nend\n\
function inc(x: Int32) returns Int32\n  effects none\n  requires x >= 0 and x <= 100\n  ensures result >= 1\ndo\n  return x + 1\nend\n\
function sib(a: Int32, b: Int32) returns Int32\n  effects none\n  requires a >= 0 and a <= 100\ndo\n  let s = a + 1\n  return s + b\nend\n";

/// `helper`'s `requires` is proved at its only call site, so with `--entry api` it is dropped.
const ENTRY_SRC: &str = "\
function helper(x: Int32) returns Int32\n  effects none\n  requires x >= 0 and x <= 1000\ndo\n  return x * 2\nend\n\
function api(x: Int32) returns Int32\n  effects none\n  requires x >= 0 and x <= 100\ndo\n  return helper(x) + 1\nend\n";

fn module(src: &str) -> Result<Module, String> {
    let m = parse_module(src).map_err(|e| e.to_string())?;
    check_module(&m).map_err(|e| e.to_string())?;
    Ok(m)
}

/// Facts at `trust` for the Rust-resolved `src`: site `s` of function `f` (its position among
/// `f`'s body sites, if any) is recorded when `keep(f, s, pos)`. Stands in for `sal prove`.
fn facts(src: &str, entries: Option<&[&str]>, trust: FactTrust, keep: &dyn Fn(&str, &ObligationSite, Option<usize>) -> bool) -> Result<ProvedFacts, String> {
    let m = module(src)?;
    let resolved = sal_core::resolve_module_for_target_cow(&m, sal_core::TargetId::Rust);
    let spec = lower_module_to_spec_mir(&resolved, entries).map_err(|e| e.to_string())?;
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let body: Vec<_> = f.sites.iter().filter(|s| s.part == SitePart::Body).map(|s| s.id).collect();
        let sites = f.sites.iter().filter(|s| keep(&f.name, s, body.iter().position(|id| *id == s.id))).map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    Ok(out)
}

fn all(_: &str, _: &ObligationSite, _: Option<usize>) -> bool {
    true
}

/// Every site certified except the second body site of `sib` (`s + b`, which can overflow).
fn all_but_sib_tail(f: &str, _: &ObligationSite, pos: Option<usize>) -> bool {
    f != "sib" || pos != Some(1)
}

fn emit_proved(src: &str, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> Result<RustProvedEmit, String> {
    let proofs = EmitProofs { facts, entries, allow_smt };
    let out = emit_rust_with_proofs(&module(src)?, &proofs).map_err(|e| e.to_string())?;
    // The shared `--proofs` entry point emits exactly the same Rust.
    let shared = emit_module_with_proofs(&module(src)?, EmitTarget::Rust, &proofs).map_err(|e| e.to_string())?;
    assert_eq!(shared, out.code);
    Ok(out)
}

fn emit_plain(src: &str) -> Result<String, String> {
    emit_module(&module(src)?, EmitTarget::Rust).map_err(|e| e.to_string())
}

/// The text of emitted function `name` (up to the next top-level item).
fn fn_text<'s>(source: &'s str, name: &str) -> &'s str {
    let start = source.find(&format!("fn {name}(")).unwrap_or(source.len());
    let rest = &source[start..];
    &rest[..rest.find("\n}\n").map_or(rest.len(), |e| e + 3)]
}

#[test]
fn certified_sites_drop_the_checked_helpers() -> TestResult {
    let plain = emit_plain(SRC)?;
    let proved = emit_proved(SRC, &facts(SRC, None, FactTrust::Certified, &all_but_sib_tail)?, None, false)?;
    let src = &proved.code;
    for helper in ["sal_add_i32(", "sal_mul_i32(", "sal_div_i32(", "sal_rem_i32(", "sal_neg_i32(", "sal_shr_u32_", "sal_rotl_u32_", "sal_narrow", "sal_idx_i64("] {
        assert!(plain.contains(helper), "unproved source lacks `{helper}`:\n{plain}");
    }
    for (f, gone, unchecked) in [
        ("scale", "sal_mul_", "wrapping_mul"),
        ("scale", "sal_sub_", "wrapping_sub"),
        ("scale", "sal_add_", "wrapping_add"),
        ("scale", "sal_div_", "wrapping_div"),
        ("scale", "sal_rem_", "wrapping_rem"),
        ("bits", "sal_shr_", "wrapping_shr"),
        ("bits", "sal_rotl_", "rotate_left"),
        ("bits", "sal_narrow", "as u32"),
        ("narrow", "sal_narrow", "as i16"),
        ("flip", "sal_neg_", "wrapping_neg"),
        ("pick", "sal_idx_", "as usize"),
    ] {
        let body = fn_text(src, f);
        assert!(!body.contains(gone) && body.contains(unchecked), "`{f}`: expected `{unchecked}` without `{gone}`:\n{body}");
    }
    // Exported `requires` stay checked; `inc`'s proved `ensures` is dropped.
    assert!(fn_text(src, "scale").contains("sal_trap(") && fn_text(&plain, "inc").matches("sal_trap(").count() == 2);
    assert_eq!(fn_text(src, "inc").matches("sal_trap(").count(), 1, "{src}");
    assert!(proved.elided.contains(&"inc ensures 0".to_string()), "{:?}", proved.elided);
    // Unused trapping helpers are no longer emitted at all (`sib` still needs the `i32` ones).
    for helper in ["fn sal_narrow", "fn sal_idx_i64", "fn sal_rotl_u32", "fn sal_shr_u32", "fn sal_neg_i64"] {
        assert!(!src.contains(helper), "`{helper}` still emitted:\n{src}");
    }
    Ok(())
}

#[test]
fn an_unproved_sibling_site_keeps_its_check() -> TestResult {
    let proved = emit_proved(SRC, &facts(SRC, None, FactTrust::Certified, &all_but_sib_tail)?, None, false)?;
    let sib = fn_text(&proved.code, "sib");
    assert_eq!((sib.matches("wrapping_add").count(), sib.matches("sal_add_i32(").count()), (1, 1), "{sib}");
    assert!(proved.body.iter().any(|l| l.starts_with("sib: 1 body check")), "{:?}", proved.body);
    Ok(())
}

#[test]
fn stale_forged_and_smt_only_facts_fail_closed() -> TestResult {
    let plain = emit_plain(SRC)?;
    let mut forged = facts(SRC, None, FactTrust::Certified, &all)?;
    for f in forged.functions.values_mut() {
        f.fir_hash[0] ^= 0xff;
    }
    let out = emit_proved(SRC, &forged, None, false)?;
    assert_eq!(out.code, plain, "forged hashes must elide nothing");
    assert!(out.notes.iter().any(|n| n.contains("FIR hash mismatch")), "{:?}", out.notes);
    // Facts filed under another function's name certify nothing either.
    let mut renamed = ProvedFacts::default();
    for (name, f) in facts(SRC, None, FactTrust::Certified, &all)?.functions {
        renamed.functions.insert(format!("{name}X"), f);
    }
    assert_eq!(emit_proved(SRC, &renamed, None, false)?.code, plain);
    let smt = facts(SRC, None, FactTrust::SmtChecked, &all)?;
    assert_eq!(emit_proved(SRC, &smt, None, false)?.code, plain, "SMT-only facts need `--elide=smt`");
    // One edited byte in `scale` makes its facts stale; its siblings keep their elision.
    let edited = SRC.replace("x * 3", "x * 4");
    let stale = emit_proved(&edited, &facts(SRC, None, FactTrust::Certified, &all)?, None, false)?;
    assert!(fn_text(&stale.code, "scale").contains("sal_mul_i32("), "{}", stale.code);
    assert!(fn_text(&stale.code, "flip").contains("wrapping_neg"), "{}", stale.code);
    assert!(stale.notes.iter().any(|n| n.contains("`scale`: FIR hash mismatch")), "{:?}", stale.notes);
    Ok(())
}

#[test]
fn dropped_requires_make_non_entry_functions_private() -> TestResult {
    let entries: &[&str] = &["api"];
    let proved = emit_proved(ENTRY_SRC, &facts(ENTRY_SRC, Some(entries), FactTrust::Certified, &all)?, Some(entries), false)?;
    let src = &proved.code;
    assert!(proved.elided.contains(&"helper requires 0".to_string()), "{:?}", proved.elided);
    assert!(src.contains("\nfn helper(") && !src.contains("pub fn helper(") && src.contains("pub fn api("), "{src}");
    assert!(!fn_text(src, "helper").contains("sal_trap(") && fn_text(src, "api").contains("sal_trap("), "{src}");
    // Without `--entry` every function is exported, so no `requires` is ever dropped.
    let open = emit_proved(ENTRY_SRC, &facts(ENTRY_SRC, None, FactTrust::Certified, &all)?, None, false)?;
    assert!(open.elided.iter().all(|e| !e.contains("requires")) && open.code.contains("pub fn helper("));
    Ok(())
}

/// The first runnable `rustc` (`$RUSTC`, else `rustc`). A missing one fails closed (panics)
/// unless `SAL_ALLOW_MISSING_TOOLS` allows skipping it, in which case `None` (no run checks).
fn rustc() -> Option<PathBuf> {
    let bin = PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()));
    let found = Command::new(&bin).arg("--version").output().is_ok_and(|o| o.status.success()).then_some(bin);
    missing_tools::require_found("rustc", "RUSTC", found)
}

/// Compiles `source` + `driver` in `dir` as `name` and returns the binary path.
fn build(rustc: &Path, dir: &Path, name: &str, source: &str, driver: &str) -> Result<PathBuf, String> {
    let (src, bin) = (dir.join(format!("{name}.rs")), dir.join(name));
    std::fs::write(&src, format!("{source}\n{driver}\n")).map_err(|e| e.to_string())?;
    let out = Command::new(rustc).args(["--edition", "2024", "-o"]).arg(&bin).arg(&src).output().map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("rustc {name}: {}\n{source}", String::from_utf8_lossy(&out.stderr)));
    }
    Ok(bin)
}

fn run(bin: &Path, arg: &str) -> Result<Output, String> {
    Command::new(bin).arg(arg).output().map_err(|e| e.to_string())
}

const DRIVER: &str = "fn main() {
    if std::env::args().nth(1).as_deref() == Some(\"trap\") {
        println!(\"{}\", sib(0, i32::MAX));
        return;
    }
    let mut acc: u64 = 0;
    let mut mix = |v: i64| acc = acc.wrapping_mul(1_000_003).wrapping_add(v as u64);
    for x in 0..=1000 { mix(i64::from(scale(x))); }
    for k in 0..32 { for x in [0_u32, 1, 0xdead_beef, u32::MAX, 0x8000_0001] { mix(i64::from(bits(x, k))); } }
    for x in -1000..=1000_i64 { mix(i64::from(narrow(x))); }
    for x in -999..=1000 { mix(i64::from(flip(x))); }
    for i in 0..4 { mix(pick(i)); }
    for a in 0..=100 { mix(i64::from(sib(a, -5))); mix(i64::from(inc(a))); mix(i64::from(api(a))); }
    println!(\"{acc}\");
}";

#[test]
fn emitted_rust_is_bit_identical_and_unproved_sites_still_trap() -> TestResult {
    let Some(rustc) = rustc() else {
        return Ok(());
    };
    let combined = format!("{SRC}{ENTRY_SRC}");
    let entries: &[&str] = &["scale", "bits", "narrow", "flip", "pick", "inc", "sib", "api"];
    let proved = emit_proved(&combined, &facts(&combined, Some(entries), FactTrust::Certified, &all_but_sib_tail)?, Some(entries), false)?;
    assert!(proved.elided.contains(&"helper requires 0".to_string()), "{:?}", proved.elided);
    let dir = std::env::temp_dir().join(format!("sal_rs_proofs_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let plain_bin = build(&rustc, &dir, "plain", &emit_plain(&combined)?, DRIVER)?;
    let proved_bin = build(&rustc, &dir, "proved", &proved.code, DRIVER)?;
    let (a, b) = (run(&plain_bin, "sum")?, run(&proved_bin, "sum")?);
    assert!(a.status.success() && b.status.success(), "{a:?}\n{b:?}");
    eprintln!("parity checksum: {}", String::from_utf8_lossy(&a.stdout).trim());
    assert!(!a.stdout.is_empty());
    assert_eq!(a.stdout, b.stdout, "unproved and proved outputs differ");
    for bin in [&plain_bin, &proved_bin] {
        let out = run(bin, "trap")?;
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("sal: integer overflow"), "{out:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
