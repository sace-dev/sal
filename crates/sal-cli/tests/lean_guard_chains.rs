//! Lean `law` proofs over long `if`-return guard chains stay small, and laws cite callee `ensures`.
//!
//! `admit` returns early from ten sequential guards over a record of `Bool` and choice fields.
//! Each law unfolds the whole chain. `sal_ok` must prune the dead branches while it splits;
//! a contextual `simp_all` used to run out of heartbeats here. `risk` has the same shape but
//! carries `ensures` bounds, so a law over sums of `risk` calls cites `risk.noFault` and
//! `risk.ensures_<i>_holds` (a `$call` rule) instead of unfolding every copy of the chain.
//! A planted false law in each module must still fail.

#![cfg(unix)]

mod backend_parity;

use backend_parity::temp_dir;
use std::process::Command;
use std::time::Instant;

const RECORD: &str = r"
  choice Mode
    ModeIdle
    ModeRun
    ModeHalt
  end

  choice Level
    LevelLow
    LevelMid
    LevelHigh
  end

  record Req
    ready: Bool
    armed: Bool
    locked: Bool
    mode: Mode
    level: Level
    urgent: Bool
    retry: Bool
    owner: Bool
    sealed: Bool
    audit: Bool
  end
";

const CHAIN: &str = r"
  do
    if not r.ready
      return 1
    end
    if r.locked
      return 2
    end
    if not r.armed
      return 3
    end
    if r.mode == ModeHalt
      return 4
    end
    if r.level == LevelLow
      return 5
    end
    if r.retry and not r.urgent
      return 6
    end
    if not r.owner
      return 7
    end
    if r.sealed
      return 8
    end
    if r.mode == ModeIdle and not r.urgent
      return 9
    end
    if not r.audit
      return 10
    end
    return 0
  end
";

const GUARD_LAWS: &str = r"
  law admitNeedsReady(r: Req)
    ensures admit(r) == 0 implies r.ready
  end

  law admitRejectsLocked(r: Req)
    ensures r.locked implies admit(r) != 0
  end

  law admitRejectsHalt(r: Req)
    ensures r.mode == ModeHalt implies admit(r) != 0
  end

  law admitAllGuards(r: Req)
    ensures admit(r) == 0 implies r.ready and r.armed and not r.locked and r.owner and not r.sealed and r.audit
  end

  law admitCodeInRange(r: Req)
    ensures admit(r) >= 0 and admit(r) <= 10
  end

  law admitWrongSealed(r: Req)
    ensures admit(r) == 0 implies r.sealed
  end
";

const RISK_LAWS: &str = r"
  law riskSumBounded(a: Req, b: Req)
    ensures risk(a) + risk(b) <= 20
  end

  law riskSumNonNegative(a: Req, b: Req, c: Req)
    ensures risk(a) + risk(b) + risk(c) >= 0
  end

  law riskSumTooTight(a: Req, b: Req)
    ensures risk(a) + risk(b) <= 19
  end
";

/// `sal <args>` in `dir`: exit status and combined output.
fn sal(dir: &std::path::Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).output().expect("sal");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// Proves `src` cold and checks every law: `good` ones kernel-proved, `bad` ones not.
fn prove_laws(label: &str, src: &str, good: &[&str], bad: &str) -> String {
    let dir = temp_dir(label);
    std::fs::write(dir.join("m.sal"), src).expect("source");
    let (ok, lean) = sal(&dir, &["emit", "lean", "m.sal"]);
    assert!(ok && !lean.contains("sorry"), "{lean}");
    let start = Instant::now();
    let (_, report) = sal(&dir, &["prove", "--lean", "--no-cache", "m.sal"]);
    let secs = start.elapsed().as_secs_f64();
    eprintln!("{label}: cold prove {secs:.1}s\n{report}");
    for law in good {
        let row = report.lines().find(|l| l.contains(&format!("::{law}#")) && l.contains("ensures clause 0")).unwrap_or_else(|| panic!("no row for {law}\n{report}"));
        assert!(row.starts_with("PROVED  kernel"), "{law} not kernel-proved:\n{report}");
    }
    assert!(report.lines().any(|l| l.contains(&format!("::{bad}#")) && !l.starts_with("PROVED")), "planted false law {bad} must fail:\n{report}");
    assert!(!report.contains("heartbeats"), "a law ran out of heartbeats:\n{report}");
    assert!(secs < 150.0, "cold prove took {secs:.1}s");
    let _ = std::fs::remove_dir_all(dir);
    lean
}

#[test]
fn guard_chain_laws_prune_dead_branches() {
    if !backend_parity::require_lean() { return; }
    let src = format!("namespace fx.guards\n{RECORD}\n  function admit(r: Req) returns Int\n{CHAIN}\n{GUARD_LAWS}end\n");
    let good = ["admitNeedsReady", "admitRejectsLocked", "admitRejectsHalt", "admitAllGuards", "admitCodeInRange"];
    prove_laws("guard_chain", &src, &good, "admitWrongSealed");
}

#[test]
fn law_cites_callee_ensures() {
    if !backend_parity::require_lean() { return; }
    let header = "  function risk(r: Req) returns Int\n    ensures result >= 0\n    ensures result <= 10\n";
    let src = format!("namespace fx.risk\n{RECORD}\n{header}{CHAIN}\n{RISK_LAWS}end\n");
    let lean = prove_laws("law_modular", &src, &["riskSumBounded", "riskSumNonNegative"], "riskSumTooTight");
    let law = lean.split("theorem «$SalProof».fx.risk.riskSumBounded").nth(1).expect("law theorem");
    let law = law.split("\ntheorem ").next().unwrap_or_default();
    assert!(law.contains("«$call0»") && law.contains("risk.ensures_1_holds"), "the law must cite `risk` modularly:\n{law}");
    assert!(lean.contains("theorem «$SalProof».fx.risk.risk.noFault"), "`risk.noFault` must be emitted for the law");
}
