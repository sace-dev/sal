//! SSOT wave 1D regressions across the prover, the property tester and the Lean extraction:
//!
//! * `sal prove` maps kernel theorems to obligation sites through the structured
//!   [`LeanTheoremTarget`]s the emitter records, never by re-parsing theorem names;
//! * a 128-bit `subSlice` bound reaches Lean as its exact value (never truncated to `Int64`);
//! * `sal test` never prints a pass whose shown cases were all discarded, and never re-runs an
//!   enumerated domain with `requires`-guided cases;
//! * `sal prove --entry` ignores laws it left out, and a law with `requires` is answered from
//!   the proof cache.

use sal_codegen::emit::{LeanEmitOptions, LeanTheoremTarget, emit_lean};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirModule, FirType, lower_module_to_fir};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn ssot_fir(src: &str) -> FirModule {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

fn ssot_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_ssot_prover_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

fn ssot_sal(dir: &Path, args: &[&str]) -> (Output, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

const TARGETS_SRC: &str = "function bump(x: Int) returns Int\n  requires x < 1000\n  ensures result > x\n  return x + 1\nend\n\n\
law oneClause(a: UInt8)\n  ensures a == a\nend\n\n\
law twoClauses(a: UInt8)\n  ensures a == a\n  ensures a >= 0\nend\n";

#[test]
fn every_discharging_theorem_carries_its_structured_target() {
    let emitted = emit_lean(&ssot_fir(TARGETS_SRC), &LeanEmitOptions::default()).expect("emit");
    let target = |suffix: &str| emitted.targets.iter().find(|(t, _)| t.ends_with(suffix)).map(|(_, x)| x.clone());
    assert_eq!(target(".bump.noFault"), Some(LeanTheoremTarget::FnNoFault("bump".into())), "{:?}", emitted.targets);
    assert_eq!(target(".bump.ensures_0_holds"), Some(LeanTheoremTarget::FnEnsures("bump".into(), 0)));
    assert_eq!(target(".oneClause"), Some(LeanTheoremTarget::LawEnsures("oneClause".into(), 0)));
    assert_eq!(target(".twoClauses.holds_1"), Some(LeanTheoremTarget::LawEnsures("twoClauses".into(), 1)));
    assert!(emitted.targets.keys().all(|t| emitted.theorems.contains(t)), "targets name emitted theorems only");
    assert_eq!(emitted.targets.len(), 5, "rules and helper lemmas discharge nothing: {:?}", emitted.targets);
    let t = LeanTheoremTarget::FnNoFault("bump".into());
    assert!(t.covers(sal_mir::fir::SitePart::Body) && !t.covers(sal_mir::fir::SitePart::Ensures(0)) && t.owner() == "bump");
}

const CUT_SRC: &str = "function cut(s: Slice<Int>, a: Int, b: Int) returns Int\n  return sliceLength(subSlice(s, a, b))\nend\n";

#[test]
fn wide_sub_slice_bounds_reach_lean_exactly() {
    let narrow = emit_lean(&ssot_fir(CUT_SRC), &LeanEmitOptions::default()).expect("emit").source;
    assert!(narrow.contains("SalRt.subSliceOk "), "Int64 bounds keep the prelude predicate");
    for w in [IntWidth::Int128, IntWidth::UInt128] {
        let mut fir = ssot_fir(CUT_SRC);
        for p in fir.functions.iter_mut().flat_map(|f| f.params.iter_mut()).filter(|p| p.bind.ty == FirType::Int(IntWidth::Int64)) {
            p.bind.ty = FirType::Int(w);
        }
        let wide = emit_lean(&fir, &LeanEmitOptions::default()).expect("emit").source;
        let tag = if w == IntWidth::Int128 { "I128" } else { "U128" };
        assert!(wide.contains(&format!("_root_.Decidable.decide (0 ≤ (SalRt.val{tag} ")), "{w:?} bounds compare exactly:\n{wide}");
        assert!(!wide.contains("SalRt.subSliceOk "), "{w:?} bounds must never be truncated to Int64 for the check");
    }
}

const NARROW_LAWS: &str = "law narrowFar(x: Int64)\n  requires x >= 1000000000000 and x <= 1000000000010\n  ensures x > 0\nend\n\n\
law neverU8(a: UInt8)\n  requires a >= 10 and a <= 20 and a % 2 == 0 and a % 2 == 1\n  ensures a > 0\nend\n";

#[test]
fn guided_passes_are_not_contradictory_and_enumerated_domains_are_not_rerun() {
    let dir = ssot_dir("guided");
    let file = dir.join("narrow.sal");
    std::fs::write(&file, NARROW_LAWS).expect("write");
    let (_, text) = ssot_sal(&dir, &["test", "--no-prop-cache", file.to_str().expect("utf8")]);
    let pass = text.lines().find(|l| l.starts_with("PASS law   narrowFar ")).unwrap_or_else(|| panic!("{text}"));
    assert!(pass.contains("(1000 cases, all discarded by `requires`; 1000 requires-guided cases, 0 discarded)"), "{pass}");
    assert!(text.contains("FAIL law   neverU8: too many discarded inputs (256 of 256 rejected by `requires`, none passed)"), "an enumerated domain is not re-run:\n{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

const ENTRY_SRC: &str = "function safeAdd(a: UInt8) returns UInt16\n  return (a as UInt16) + 1\nend\n\n\
law brokenElsewhere(x: UInt8)\n  ensures x < 100\nend\n";

const CACHED_SRC: &str = "law guardedOk(x: UInt8)\n  requires x < 10\n  requires x + 1 > 0\n  ensures x + 1 > x\nend\n";

#[test]
fn prove_entry_ignores_left_out_laws_and_requires_laws_come_from_the_cache() {
    let dir = ssot_dir("entry");
    let file = dir.join("entry.sal");
    std::fs::write(&file, ENTRY_SRC).expect("write");
    let path = file.to_str().expect("utf8");
    let (out, text) = ssot_sal(&dir, &["prove", "--solver", "rust", "--entry", "safeAdd", path]);
    assert!(out.status.success() && !text.contains("law `brokenElsewhere` fails"), "{text}");
    let (out, text) = ssot_sal(&dir, &["prove", "--solver", "rust", path]);
    assert!(!out.status.success() && text.contains("brokenElsewhere"), "without --entry the broken law is refuted:\n{text}");
    let file = dir.join("cached.sal");
    std::fs::write(&file, CACHED_SRC).expect("write");
    let path = file.to_str().expect("utf8");
    let (first, text) = ssot_sal(&dir, &["prove", "--json", "--solver", "rust", path]);
    assert!(first.status.success(), "{text}");
    let (second, text) = ssot_sal(&dir, &["prove", "--json", "--solver", "rust", path]);
    let rows: Vec<&str> = text.lines().filter(|l| l.contains("\"owner\":\"guardedOk\"")).collect();
    assert!(second.status.success() && !rows.is_empty(), "{text}");
    assert!(rows.iter().filter(|l| l.contains("\"status\":\"proved\"")).all(|l| l.contains("\"cached\":true")), "{text}");
    let _ = std::fs::remove_dir_all(&dir);
}
