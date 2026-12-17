//! `FIR` 3.1 end to end: `edit Slice<T>` writes (a byte encoder, an in-place clamp loop, a fill
//! loop and a swap) and a `Decimal` ledger (deposit / withdraw / fee / negate) prove in
//! `sal prove` and in `sal emit lean --prove`; planted overflow, post-condition and bounds bugs
//! are refuted with replayed counterexamples; and `sal check` runs no `FIR` / SMT / Lean work.

#![cfg(unix)]

mod backend_parity;

use backend_parity::{lean_available, temp_dir};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const LEDGER: &str = r"
record Account
  balance: Decimal
  fees: Decimal
end

function deposit(acct: Account, amount: Decimal) returns Account
 requires acct.balance >= 0 and acct.balance <= 100000
 requires acct.fees >= 0 and acct.fees <= 100000
 requires amount > 0.00 and amount <= 50000.00
 ensures result.balance == acct.balance + amount
 ensures result.balance > acct.balance
 return Account(balance: acct.balance + amount, fees: acct.fees)
end

function withdraw(balance: Decimal, amount: Decimal) returns Decimal
 requires balance >= 0 and balance <= 100000
 requires amount > 0 and amount <= balance
 ensures result >= 0
 ensures result < balance
 return balance - amount
end

function feeFor(units: Int32) returns Decimal
 requires units >= 0 and units <= 1000000
 ensures result >= 0
 ensures result <= 25000
 let rate: Decimal = 0.025
 return (units as Decimal) * rate
end

function negate(x: Decimal) returns Decimal
 ensures result + x == 0
 return -x
end
";

const SLICES: &str = r"
function encodeU16LE(edit out: Slice<UInt8>, at: Int, v: UInt16) returns Unit
 requires at >= 0 and at <= sliceLength(out) - 2
 ensures sliceLength(out) == old(sliceLength(out))
 ensures sliceGet(out, at) == ((v % 256) as UInt8)
 ensures sliceGet(out, at + 1) == ((v / 256) as UInt8)
 sliceSet(edit out, at, (v % 256) as UInt8)
 sliceSet(edit out, at + 1, (v / 256) as UInt8)
end

function clampInPlace(edit s: Slice<Int>, lo: Int, hi: Int) returns Unit
 requires lo <= hi
 ensures sliceLength(s) == old(sliceLength(s))
 for i in 0..sliceLength(s)
   let x = sliceGet(s, i)
   if x < lo
     sliceSet(edit s, i, lo)
   else
     if x > hi
       sliceSet(edit s, i, hi)
     end
   end
 end
end

function fillBytes(edit out: Slice<UInt8>, v: UInt8) returns Unit
 ensures sliceLength(out) == old(sliceLength(out))
 for i in 0..sliceLength(out)
   sliceSet(edit out, i, v)
 end
end

function swap(edit s: Slice<Int>, i: Int, j: Int) returns Unit
 requires i >= 0 and i < sliceLength(s)
 requires j >= 0 and j < sliceLength(s)
 ensures sliceLength(s) == old(sliceLength(s))
 ensures sliceGet(s, i) == old(sliceGet(s, j))
 ensures sliceGet(s, j) == old(sliceGet(s, i))
 let a = sliceGet(s, i)
 let b = sliceGet(s, j)
 sliceSet(edit s, i, b)
 sliceSet(edit s, j, a)
end
";

const BUGS: &str = r"
function depositUnbounded(balance: Decimal, amount: Decimal) returns Decimal
 return balance + amount
end

function withdrawBad(balance: Decimal, amount: Decimal) returns Decimal
 requires balance >= 0 and balance <= 100000
 requires amount > 0 and amount <= 100000
 ensures result >= 0
 return balance - amount
end

function tinyFee(units: Int32) returns Decimal
 let rate: Decimal = 0.0000000000000000000000000001
 return (units as Decimal) * rate * rate
end

function writeBad(edit s: Slice<Int>, i: Int) returns Unit
 requires i >= 0 and i <= sliceLength(s)
 sliceSet(edit s, i, 0)
end
";

fn z3_available() -> bool {
    std::env::var_os("SAL_Z3").is_some() || Command::new("z3").arg("-version").output().is_ok_and(|o| o.status.success())
}

fn sal(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("key")).args(args).output().expect("sal");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

fn summary(report: &str) -> &str {
    report.lines().find(|l| l.starts_with("prove: ")).unwrap_or_else(|| panic!("no summary in\n{report}"))
}

fn lean_proves(dir: &Path, file: &str, theorems: Option<usize>) {
    let (ok, out) = sal(dir, &["emit", "lean", "--prove", "-o", "out.lean", file]);
    let want = theorems.map_or_else(|| " theorem(s) with lean".to_string(), |n| format!("proved {n} theorem(s) with lean"));
    assert!(ok && out.contains(&want), "{file}\n{out}");
    let axioms = out.lines().find(|l| l.starts_with("axioms:")).unwrap_or_default();
    assert!(!axioms.contains("sorry") && axioms.split([',', ' ', ':']).filter(|a| !a.is_empty()).all(|a| ["axioms", "propext", "Quot.sound", "Classical.choice"].contains(&a)), "{out}");
}

#[test]
fn decimal_ledger_proves_in_smt_and_lean() {
    if !z3_available() { return; }
    let dir = temp_dir("fir31_ledger");
    std::fs::write(dir.join("ledger.sal"), LEDGER).expect("source");
    let (ok, report) = sal(&dir, &["prove", "--no-cache", "ledger.sal"]);
    assert!(ok, "{report}");
    assert!(summary(&report).contains("13 obligations: 13 proved") && summary(&report).contains("0 refuted, 0 unknown"), "{report}");
    for site in ["deposit#s0  AddOverflow", "withdraw#s0  SubOverflow", "feeFor#s0  MulOverflow", "negate#s0  NegOverflow"] {
        assert!(report.lines().any(|l| l.starts_with("PROVED") && l.contains(site)), "{site}\n{report}");
    }
    if lean_available() {
        lean_proves(&dir, "ledger.sal", Some(11));
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn edit_slices_prove_in_smt_and_lean() {
    if !lean_available() { return; }
    let dir = temp_dir("fir31_slices");
    std::fs::write(dir.join("slices.sal"), SLICES).expect("source");
    let (ok, report) = sal(&dir, &["prove", "--no-cache", "--lean", "slices.sal"]);
    assert!(ok, "{report}");
    assert!(summary(&report).contains("0 refuted, 0 unknown"), "{report}");
    for f in ["encodeU16LE", "clampInPlace", "fillBytes", "swap"] {
        assert!(report.lines().any(|l| l.contains(&format!("{f}#")) && l.contains("ensures clause")), "{f}\n{report}");
    }
    lean_proves(&dir, "slices.sal", None);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn planted_overflow_and_bounds_bugs_are_refuted() {
    if !z3_available() { return; }
    let dir = temp_dir("fir31_bugs");
    std::fs::write(dir.join("bugs.sal"), BUGS).expect("source");
    let (_, report) = sal(&dir, &["prove", "--no-cache", "bugs.sal"]);
    for site in ["depositUnbounded#s0  AddOverflow", "withdrawBad#s1  ensures clause 0", "tinyFee#s1  MulOverflow", "writeBad#s0  SliceBounds"] {
        assert!(report.lines().any(|l| l.starts_with("REFUTED") && l.contains(site)), "{site}\n{report}");
    }
    assert!(report.contains("counterexample (replayed): balance = 9999999999999999999999999999999999"), "{report}");
    assert!(report.contains("PROVED  smt1   tinyFee#s0  MulOverflow"), "the first product fits:\n{report}");
    assert!(summary(&report).contains("4 refuted, 0 unknown"), "{report}");
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn check_runs_no_fir_smt_or_lean() {
    let dir = temp_dir("fir31_firewall");
    let fake = dir.join("fake-prover");
    std::fs::write(&fake, format!("#!/bin/sh\ntouch {}\nexit 1\n", dir.join("invoked").display())).expect("fake");
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    for (name, src) in [("ledger.sal", LEDGER), ("slices.sal", SLICES), ("bugs.sal", BUGS)] {
        std::fs::write(dir.join(name), src).expect("source");
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(["check", name])
            .env("SAL_Z3", &fake).env("SAL_BITWUZLA", &fake).env("SAL_LEAN", &fake).env("HOME", &dir).env("PATH", &dir)
            .output().expect("sal");
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("verified"), "{name}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("obligations"), "{name}: check reports no proof obligations");
    }
    assert!(!dir.join("invoked").exists(), "`sal check` must not run a solver or Lean");
    let _ = std::fs::remove_dir_all(dir);
}
