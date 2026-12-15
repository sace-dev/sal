//! Phase 1.1.3: live parity between the executable Lean 4 `ClosuresModel` / `SuspendPoly`
//! oracle (`sal-lean-oracle`) and the canonical decision matrix in
//! `sal_burnin::lean_oracle::p113`. Covers every closure capture combination, seeded capture
//! environments, the `must` ledger (task → closure → consumed, cancellation), and exhaustive
//! higher-order `instSig` / `WellSigned` signatures.
//!
//! The live `sal_core::check_module` <-> Lean differential over real SAL programs for the same
//! capture matrix, `must` lifecycle and `SuspendPoly` signatures is `p113_lean_checker_parity.rs`.

#![cfg(unix)]
#![forbid(unsafe_code)]
#![warn(clippy::pedantic)]

use sal_burnin::lean_oracle::p113::{
    CaptureCase, CaptureMode, SIG_MASKS, expected_inst_sig, expected_well_signed, fault,
    inst_sig_query, ok, well_signed_query,
};
use sal_burnin::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use sal_burnin::rng::Rng;
use std::time::Duration;
mod common;

type Case = (String, LeanOracleResult);

fn oracle() -> Option<LeanBatchOracle> {
    common::lean_oracle(Duration::from_mins(2))
}

/// Assert the Lean oracle reproduces every reference verdict, then report the query count.
fn parity(suite: &str, cases: &[Case]) {
    let Some(oracle) = oracle() else { return };
    let divergences = oracle.divergences(cases).expect("Lean oracle batch");
    assert!(
        divergences.is_empty(),
        "{suite}: {} of {} Lean queries diverge:\n{divergences:#?}",
        divergences.len(),
        cases.len()
    );
    eprintln!("{suite}: {} live Lean queries, 0 divergences", cases.len());
}

// ---------------------------------------------------------------- closure captures

#[test]
fn capture_matrix_matches_lean() {
    let matrix = CaptureCase::matrix();
    assert_eq!(matrix.len(), 48);
    let accepted = matrix.iter().filter(|c| c.expected() == ok(1)).count();
    // Never aliased: non-`must` `read` (any mutability or escape), non-`must` mutable
    // non-escaping `edit`, and `take` (any mutability or escape, `must` or not).
    assert_eq!(accepted, 4 + 1 + 4 + 4);
    let cases = matrix.iter().map(|c| (c.query(), c.expected())).collect::<Vec<_>>();
    parity("capture", &cases);
}

/// Fold the model's `canCapture`: shared `read`s, or one `edit`/`take` per location.
fn captures_expected(args: &[(CaptureMode, usize, usize)]) -> LeanOracleResult {
    let mut env: Vec<(CaptureMode, usize)> = Vec::new();
    for &(mode, _, loc) in args {
        let fits = env
            .iter()
            .all(|&(held, at)| at != loc || (!mode.writes() && !held.writes()));
        if !fits {
            return fault("aliasConflict");
        }
        env.push((mode, loc));
    }
    ok(env.len())
}

#[test]
fn capture_environments_match_lean() {
    use CaptureMode::{Edit, Read, Take};
    #[rustfmt::skip]
    let targeted: [&[(CaptureMode, usize, usize)]; 8] = [
        &[(Read, 0, 0), (Read, 1, 0), (Read, 2, 0)],
        &[(Edit, 0, 0), (Edit, 1, 1), (Take, 2, 2)],
        &[(Read, 0, 0), (Edit, 1, 0)],
        &[(Edit, 0, 0), (Read, 1, 0)],
        &[(Take, 0, 0), (Take, 1, 0)],
        &[(Edit, 0, 0), (Edit, 0, 0)],
        &[(Read, 0, 1), (Take, 0, 1)],
        &[(Read, 3, 2), (Edit, 3, 1), (Read, 4, 2)],
    ];
    let mut lists = targeted.iter().map(|args| args.to_vec()).collect::<Vec<_>>();
    let modes = [Read, Read, Read, Edit, Take];
    let mut rng = Rng::new(0x5a1_c105);
    for _ in 0..400 {
        let len = 1 + rng.range(5);
        lists.push(
            (0..len)
                .map(|_| (modes[rng.range(5)], rng.range(4), rng.range(3)))
                .collect(),
        );
    }
    let cases = lists
        .iter()
        .map(|args| {
            let tokens = args.iter().map(|(m, c, l)| format!(" {}:{c}:{l}", m.keyword()));
            let query = format!("captures{}", tokens.collect::<String>());
            (query, captures_expected(args))
        })
        .collect::<Vec<_>>();
    let accepted = cases.iter().filter(|(_, v)| *v != fault("aliasConflict")).count();
    assert!(accepted >= 40 && accepted + 40 <= cases.len(), "{accepted}");
    parity("captures", &cases);
}

// ---------------------------------------------------------------- `must` ledger

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Holder {
    Task(usize),
    Closure(usize),
    Transit(usize, usize),
    Consumed,
    Finalized,
}

/// `must_ledger` replies: 1 task, 2 closure, 3 transit, 4 consumed, 5 finalized.
fn holder_code(holder: Holder) -> usize {
    match holder {
        Holder::Task(_) => 1,
        Holder::Closure(_) => 2,
        Holder::Transit(..) => 3,
        Holder::Consumed => 4,
        Holder::Finalized => 5,
    }
}

/// Move `res` from `old` to `new` when `old` holds it (`moveEntry`).
fn transfer(ledger: &mut [(usize, Holder)], res: usize, old: Holder, new: Holder) -> bool {
    let entry = ledger.iter_mut().find(|entry| **entry == (res, old));
    entry.map(|entry| entry.1 = new).is_some()
}

/// Reference `Cancel.retarget` for `cancel:task:closure`: the cancelled task and closure hand
/// their resources to the `finalized` heir; transit goes to a live receiver, else a live sender.
fn cancel_retarget(holder: Holder, task: usize, closure: usize) -> Holder {
    match holder {
        Holder::Task(owner) if owner == task => Holder::Finalized,
        Holder::Closure(owner) if owner == closure => Holder::Finalized,
        Holder::Transit(src, dst) if src == task && dst != task => Holder::Task(dst),
        Holder::Transit(src, dst) if dst == task && src != task => Holder::Task(src),
        Holder::Transit(src, _) if src == task => Holder::Finalized,
        other => other,
    }
}

/// Reference `mustStep` over one `must_ledger` action token; `false` when refused.
fn ledger_step(ledger: &mut Vec<(usize, Holder)>, token: &str) -> bool {
    let mut parts = token.split(':');
    let kind = parts.next().unwrap_or_default();
    let operands: Vec<usize> = parts.map(|part| part.parse().expect("operand")).collect();
    match (kind, operands.as_slice()) {
        ("mint", &[res, task]) if ledger.iter().all(|entry| entry.0 != res) => {
            ledger.push((res, Holder::Task(task)));
            true
        }
        ("mint", _) => false,
        ("send", &[res, src, dst]) => {
            transfer(ledger, res, Holder::Task(src), Holder::Transit(src, dst))
        }
        ("deliver", &[res, src, dst]) => {
            transfer(ledger, res, Holder::Transit(src, dst), Holder::Task(dst))
        }
        ("capture", &[res, task, closure]) => {
            transfer(ledger, res, Holder::Task(task), Holder::Closure(closure))
        }
        ("consume", &[res, task]) => transfer(ledger, res, Holder::Task(task), Holder::Consumed),
        ("invoke", &[res, closure]) => {
            transfer(ledger, res, Holder::Closure(closure), Holder::Consumed)
        }
        ("cancel", &[task, closure]) => {
            for entry in ledger.iter_mut() {
                entry.1 = cancel_retarget(entry.1, task, closure);
            }
            true
        }
        _ => panic!("harness bug: malformed ledger action {token}"),
    }
}

fn ledger_expected(res: usize, actions: &[String]) -> LeanOracleResult {
    let mut ledger = Vec::new();
    if !actions.iter().all(|action| ledger_step(&mut ledger, action)) {
        return fault("illegalTransfer");
    }
    let held = ledger.iter().find(|entry| entry.0 == res);
    held.map_or_else(|| fault("unknownId"), |entry| ok(holder_code(entry.1)))
}

/// A plausible action for resource `res`: usually legal for its reference holder.
fn ledger_action(rng: &mut Rng, ledger: &[(usize, Holder)], res: usize) -> String {
    let (task, closure) = (rng.range(3), 5 + rng.range(3));
    let held = ledger.iter().find(|entry| entry.0 == res).map(|entry| entry.1);
    match (held, rng.range(8)) {
        (_, 0) => format!("cancel:{task}:{closure}"),
        (_, 1) => format!("invoke:{res}:{closure}"),
        (None, _) => format!("mint:{res}:{task}"),
        (Some(Holder::Task(owner)), 2 | 3) => format!("capture:{res}:{owner}:{closure}"),
        (Some(Holder::Task(owner)), 4) => format!("send:{res}:{owner}:{}", (owner + 1) % 3),
        (Some(Holder::Task(owner)), _) => format!("consume:{res}:{owner}"),
        (Some(Holder::Closure(owner)), _) => format!("invoke:{res}:{owner}"),
        (Some(Holder::Transit(src, dst)), _) => format!("deliver:{res}:{src}:{dst}"),
        (Some(_), _) => format!("consume:{res}:{task}"),
    }
}

#[test]
fn must_ledger_matches_lean() {
    #[rustfmt::skip]
    let targeted: [(&str, &str); 10] = [
        ("0", "mint:0:0 capture:0:0:7 invoke:0:7"),
        ("0", "mint:0:0 capture:0:0:7"),
        ("0", "mint:0:0 capture:0:0:7 consume:0:0"),
        ("0", "mint:0:0 capture:0:0:7 invoke:0:7 invoke:0:7"),
        ("0", "mint:0:0 invoke:0:7"),
        ("0", "mint:0:0 capture:0:0:7 cancel:0:7"),
        ("0", "mint:0:0 capture:0:0:7 cancel:1:8 invoke:0:7"),
        ("0", "mint:0:0 send:0:0:1 cancel:1:9"),
        ("0", "mint:0:0 send:0:0:1 deliver:0:0:1 capture:0:1:6 invoke:0:6"),
        ("1", "mint:0:0 consume:0:0"),
    ];
    let mut cases = targeted
        .iter()
        .map(|(r, ops)| {
            let actions = ops.split(' ').map(str::to_owned).collect::<Vec<_>>();
            let expected = ledger_expected(r.parse().expect("id"), &actions);
            (format!("must_ledger {r} {ops}"), expected)
        })
        .collect::<Vec<_>>();
    let codes = ["4", "2", "illegalTransfer", "illegalTransfer", "illegalTransfer", "5", "4", "1", "4", "unknownId"];
    for ((_, got), want) in cases.iter().zip(codes) {
        assert!(*got == ok(want) || *got == fault(want), "{got:?} != {want}");
    }
    let mut rng = Rng::new(0x5a1_1ed9);
    for _ in 0..300 {
        let (mut ledger, mut actions) = (Vec::new(), Vec::new());
        for _ in 0..2 + rng.range(6) {
            let res = rng.range(2);
            let action = ledger_action(&mut rng, &ledger, res);
            if !ledger_step(&mut ledger, &action) {
                ledger = Vec::new();
            }
            actions.push(action);
        }
        let r = rng.range(3);
        let expected = ledger_expected(r, &actions);
        cases.push((format!("must_ledger {r} {}", actions.join(" ")), expected));
    }
    let consumed = cases.iter().filter(|(_, v)| *v == ok(4)).count();
    let refused = cases.iter().filter(|(_, v)| *v == fault("illegalTransfer")).count();
    assert!(consumed >= 20 && refused >= 20, "consumed={consumed} refused={refused}");
    parity("must_ledger", &cases);
}

// ---------------------------------------------------------------- `may_suspend` polymorphism

#[test]
fn inst_sig_matches_lean() {
    let mut cases = Vec::new();
    for ho in 0..SIG_MASKS {
        for cb in 0..SIG_MASKS {
            cases.push((inst_sig_query(ho, cb), expected_inst_sig(ho, cb)));
        }
    }
    parity("inst_sig", &cases);
}

#[test]
fn well_signed_matches_lean() {
    // Exhaustive over every (caller, higher-order, callback) signature triple.
    let mut cases = Vec::new();
    for caller in 0..SIG_MASKS {
        for ho in 0..SIG_MASKS {
            for cb in 0..SIG_MASKS {
                let query = well_signed_query(caller, ho, cb);
                cases.push((query, expected_well_signed(caller, ho, cb)));
            }
        }
    }
    let count = |want: &LeanOracleResult| cases.iter().filter(|(_, v)| v == want).count();
    assert_eq!(count(&fault("suspendViolation")) + count(&fault("effectViolation")), 32_768 - 3_125);
    // Shuffled and repeated events in the query must not change the verdict.
    cases.push(("well_signed net,suspend,io,io suspend io,net".to_owned(), ok(11)));
    cases.push(("well_signed log net,log suspend".to_owned(), fault("suspendViolation")));
    parity("well_signed", &cases);
}

#[test]
fn malformed_queries_are_invalid() {
    let invalid = fault("invalidQuery");
    let cases = [
        "capture take 1 0",
        "capture borrow 0 0 0 0",
        "capture read 0 0 0 2",
        "captures",
        "captures read:0",
        "captures edit:x:0",
        "must_ledger 0",
        "must_ledger 0 mint:0",
        "must_ledger x mint:0:0",
        "must_ledger 0 steal:0:0",
        "inst_sig io",
        "inst_sig io,gpu none",
        "well_signed none none",
        "well_signed io, none none",
    ]
    .map(|query| (query.to_owned(), invalid.clone()));
    parity("invalid", &cases);
}
