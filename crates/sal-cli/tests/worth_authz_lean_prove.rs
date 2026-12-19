//! Milestone: the pure Worth authz kernel (rights, tally, field disclosure, policy fold,
//! budget) with its contracts and laws, extracted by `sal emit lean --prove` and discharged by
//! the Lean 4 kernel — no `sorry`, standard axioms only, in under 15 seconds.

use std::path::PathBuf;
use std::process::Command;

mod worth_authz_spec;

/// Every theorem the milestone must prove (relative to `AuthzKernel.«$SalProof»`).
const EXPECTED: &[&str] = &[
    "holdsBuiltin.noFault",
    "holdsCustom.noFault",
    "branchRowShare.noFault",
    "branchRowShare.ensures_0_holds",
    "fieldBits.noFault",
    "fieldBits.ensures_0_holds",
    "fieldBits.ensures_1_holds",
    "chargeRoot.ensures_0_holds",
    "charge.noFault",
    "charge.ensures_0_holds",
    "unionCommutes",
    "unionAssociates",
    "unionIdempotent",
    "unionIdentity.holds_0",
    "unionIdentity.holds_1",
    "emptyHoldsNone",
    "builtinBitBound",
    "customSlotBound",
    "tallyUnionCommutes",
    "branchShareSeparates.holds_0",
    "branchShareSeparates.holds_1",
    "disallowedNeverApproves",
    "unseparatedApproves",
    "quorumReached",
    "quorumUnknownOnlyWhenUnknown",
    "invisibleIsWithheld",
    "withheldViewsNothing",
    "sealedNeverObserved",
    "openAlwaysObservable",
    "capabilityNonInterference",
    "sensitiveNonInterference",
    "foldOrderIndependent",
    "secretAbsorbs",
    "conflictSticks",
    "openIsNeutral",
    "chargeStaysWithinBudget",
    "chargeAdmitsWhatFits",
];

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

#[test]
fn worth_authz_kernel_is_proved_by_lean_with_std_axioms_under_15s() {
    if !lean_available() {
        eprintln!("skipping: no Lean 4.36 toolchain (set SAL_LEAN)");
        return;
    }
    let dir = std::env::temp_dir().join(format!("sal_worth_authz_lean_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    let src = dir.join("authz_kernel.sal");
    std::fs::write(&src, worth_authz_spec::authz_source()).expect("write sal");
    let out = dir.join("AuthzKernel.lean");
    let run = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "lean", "--prove", "-o"])
        .arg(&out)
        .arg(&src)
        .output()
        .expect("run sal");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(run.status.success(), "sal emit lean --prove failed:\n{stdout}\n{}", String::from_utf8_lossy(&run.stderr));
    println!("{stdout}");
    let summary = stdout.lines().find(|l| l.starts_with("proved ")).expect("summary line");
    let words: Vec<&str> = summary.split_whitespace().collect();
    let count: usize = words.get(1).and_then(|w| w.parse().ok()).expect("theorem count");
    let ms: u128 = words.iter().rev().nth(1).and_then(|w| w.parse().ok()).expect("elapsed ms");
    assert_eq!(count, EXPECTED.len(), "{stdout}");
    assert!(ms < 15_000, "proof took {ms} ms (budget 15 s)");
    let axioms = stdout.lines().find_map(|l| l.strip_prefix("axioms: ")).expect("axioms line");
    for a in axioms.split(", ").filter(|a| !a.is_empty()) {
        assert!(["propext", "Classical.choice", "Quot.sound"].contains(&a), "non-standard axiom {a}");
    }
    assert!(!stdout.contains("unproved obligations"), "{stdout}");
    let lean = std::fs::read_to_string(&out).expect("lean file");
    for t in EXPECTED {
        assert!(lean.contains(&format!("theorem «$SalProof».{t} ")), "missing theorem {t}");
    }
    for banned in ["sorry", "native_decide", "bv_decide", "axiom "] {
        assert!(!lean.split_once("namespace AuthzKernel").map_or("", |(_, g)| g).contains(banned), "emitted `{banned}`");
    }
    let _ = std::fs::remove_dir_all(&dir);
}
