//! Unit tests of [`super`]: the scratch directory refuses planted entries, and the judge accepts
//! a theorem only with a clean span, a kernel `THM_OK` verdict and admissible axioms.

use super::{LeanScratch, lean_checked_source, lean_judge};
use sal_codegen::emit::LeanEmitted;
use std::cell::Cell;
use std::path::PathBuf;

const STD: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
const MARK: &str = "SAL_AXIOM_REPORT_test";

/// A fresh test directory under the system temp dir.
fn test_base(tag: &str) -> PathBuf {
    let base = std::env::temp_dir().join(format!("sal-lean-check-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).expect("test base");
    base
}

/// Two theorems: `«$SalProof».a.noFault` (file lines 4-6) and `«$SalProof».b.noFault` (8-10).
fn two_theorems() -> LeanEmitted {
    let source = "namespace T\ndef a : Nat := 1\n\ntheorem «$SalProof».a.noFault :\n    a = 1 := by\n  rfl\n\ntheorem «$SalProof».b.noFault :\n    a = 1 := by\n  rfl\n\nend T\n";
    LeanEmitted {
        source: source.to_string(),
        theorems: vec!["«$SalProof».a.noFault".to_string(), "«$SalProof».b.noFault".to_string()],
        theorem_lines: vec![(4, 6), (8, 10)],
        namespace: "T".to_string(),
        ..LeanEmitted::default()
    }
}

/// A `lean --json` message line.
fn msg(severity: &str, line: usize, data: &str) -> String {
    format!("{{\"severity\":\"{severity}\",\"pos\":{{\"line\":{line},\"column\":0}},\"endPos\":{{\"line\":{line},\"column\":3}},\"data\":{}}}\n", serde_json::Value::String(data.to_string()))
}

/// The two kernel verdicts, both clean.
fn verdicts(check_line: usize) -> String {
    msg("information", check_line + 1, &format!("{MARK} THM_OK 0 [propext]")) + &msg("information", check_line + 1, &format!("{MARK} THM_OK 1 []"))
}

#[cfg(unix)]
#[test]
fn scratch_dir_refuses_planted_symlinks_and_existing_dirs_and_is_private() {
    use std::os::unix::fs::PermissionsExt;
    let base = test_base("plant");
    let victim = base.join("victim");
    std::fs::create_dir(&victim).expect("victim");
    std::os::unix::fs::symlink(&victim, base.join("cand0")).expect("planted symlink");
    std::fs::create_dir(base.join("cand1")).expect("planted dir");
    let k = Cell::new(0);
    let name = |_seq: u64| {
        let i = k.get();
        k.set(i + 1);
        format!("cand{i}")
    };
    let scratch = LeanScratch::create_in(&base, &name).expect("scratch dir");
    assert_eq!(scratch.path(), base.join("cand2"), "planted names must be skipped");
    let meta = std::fs::symlink_metadata(scratch.path()).expect("meta");
    assert!(meta.is_dir() && !meta.file_type().is_symlink());
    assert_eq!(meta.permissions().mode() & 0o777, 0o700, "scratch dir must be private");
    let file = scratch.write("SalCheck.lean", "x").expect("write");
    assert!(scratch.write("SalCheck.lean", "y").is_err(), "an existing file is never reused");
    assert_eq!(std::fs::read_to_string(file).expect("read"), "x");
    assert_eq!(std::fs::read_dir(&victim).expect("victim").count(), 0, "nothing may land in the symlink target");
    drop(scratch);
    assert!(!base.join("cand2").exists() && victim.exists(), "drop removes only the scratch dir");
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn scratch_dir_names_are_unique_per_call() {
    let a = LeanScratch::new("unit").expect("a");
    let b = LeanScratch::new("unit").expect("b");
    assert_ne!(a.path(), b.path());
    let name = a.path().file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
    assert!(name.starts_with(&format!("sal-unit-{}-", std::process::id())) && name.len() > 40, "{name}");
}

#[test]
fn judge_accepts_only_clean_kernel_theorems() {
    let e = two_theorems();
    let (src, check) = lean_checked_source(&e, MARK).expect("checked source");
    assert!(src.starts_with("import Lean.Util.CollectAxioms\nimport Lean.Elab.Command\n"));
    assert!(src.contains("`T.«$SalProof».b.noFault") && src.contains("toKernelEnv"), "{src}");
    let run = lean_judge(&e, &verdicts(check), MARK, check, &STD);
    assert_eq!(run.accepted.len(), 2, "{run:?}");
    assert!(run.clean);
    // An error inside `b`'s span (file lines 8-10, checked lines 10-12) rejects `b` only.
    let run = lean_judge(&e, &(msg("error", 11, "(deterministic) timeout at `whnf`") + &verdicts(check)), MARK, check, &STD);
    assert!(run.accepted.contains_key("«$SalProof».a.noFault") && run.rejected.contains_key("«$SalProof».b.noFault"), "{run:?}");
    assert!(!run.clean);
    // An error outside every theorem (a definition) rejects everything.
    let run = lean_judge(&e, &(msg("error", 4, "`T.a` has already been declared") + &verdicts(check)), MARK, check, &STD);
    assert!(run.accepted.is_empty(), "{run:?}");
}

#[test]
fn judge_rejects_missing_forged_or_unreadable_verdicts() {
    let e = two_theorems();
    let (_, check) = lean_checked_source(&e, MARK).expect("checked source");
    let only_a = msg("information", check + 1, &format!("{MARK} THM_OK 0 [propext]"));
    let run = lean_judge(&e, &only_a, MARK, check, &STD);
    assert_eq!(run.rejected.get("«$SalProof».b.noFault").map(String::as_str), Some("no kernel check verdict"));
    let not_kernel = msg("information", check + 1, &format!("{MARK} THM_OK 0 []")) + &msg("information", check + 1, &format!("{MARK} THM_FAIL 1 not_in_kernel"));
    assert!(lean_judge(&e, &not_kernel, MARK, check, &STD).rejected.contains_key("«$SalProof».b.noFault"));
    let sorry = msg("information", check + 1, &format!("{MARK} THM_OK 0 [sorryAx]")) + &msg("information", check + 1, &format!("{MARK} THM_OK 1 [Lean.ofReduceBool]"));
    assert!(lean_judge(&e, &sorry, MARK, check, &STD).accepted.is_empty());
    // A verdict printed before the check (by the module) or with another marker never counts.
    let early = msg("information", 5, &format!("{MARK} THM_OK 0 []")) + &msg("information", check + 1, "OTHER THM_OK 1 []");
    assert!(lean_judge(&e, &early, MARK, check, &STD).accepted.is_empty());
    let garbage = format!("{}not json\n", verdicts(check));
    assert!(lean_judge(&e, &garbage, MARK, check, &STD).accepted.is_empty());
    let twice = verdicts(check) + &msg("information", check + 1, &format!("{MARK} THM_OK 1 []"));
    assert!(lean_judge(&e, &twice, MARK, check, &STD).accepted.is_empty());
}

#[test]
fn checked_source_rejects_spans_that_miss_their_theorem() {
    let mut e = two_theorems();
    e.theorem_lines[1] = (7, 9);
    assert!(lean_checked_source(&e, MARK).is_err());
}
