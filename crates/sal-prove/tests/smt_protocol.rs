//! The SMT stage without a solver binary: canned solver transcripts exercise the strict
//! `(check-sat) (echo "sal-ob-<id>")` framing (desync, timeout and protocol violations kill the
//! worker and answer unknown), counterexample replay (a model refutes only when it reproduces
//! on the reference interpreter; models under loop abstraction are spurious), the soundness
//! tripwire, and red-team encoders (Euclidean division, modulo-width shift counts, eager `and`)
//! that the differential check catches. A live Z3 / Bitwuzla test runs when one is installed.

mod common;

use sal_core::IntWidth;
use sal_mir::fir::{FirModule, SiteKind, lower_module_to_fir};
use sal_prop::{CaseExecutor, ExecOutcome, PropShape};
use sal_prove::interp::FirVal;
use sal_prove::replay::{replay_fir, replay_jit};
use sal_prove::smt::diffcheck::differential_check;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::encode_lia::LiaDialect;
use sal_prove::smt::pool::{SolverKind, process_spawner};
use sal_prove::smt::vc::encode_owner;
use sal_prove::smt::worker::{ScriptedTransport, SolverAnswer, SolverWorker, Spawner, Transport};
use sal_prove::smt::EncoderBugs;
use sal_prove::{ObligationVerdict, PrefilterLaw, ProveInput, ProveOptions, ProveReport, SmtConfig, SmtEngine, TrustLevel, prove_module};
use std::sync::Arc;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::Duration;

const SRC: &str = "function shr(x: UInt16, n: UInt16) returns UInt16\n  return x >> n\nend\n\
function guarded(a: Int32) returns Bool\n  return a < 100 and a + 1 > 0\nend\n\
function bump(x: Int32) returns Int32\n  return x + 1\nend\n\
function sumTo(n: Int) returns Int\n  requires n >= 0 and n < 100000\n  var acc = 0\n  for i in 0..n\n    acc = acc + i\n  end\n  return acc\nend\n\
law remLaw(a: Int32)\n  requires a > -100 and a < 100\n  ensures a >= 0 or a % 7 <= 0\nend\n\
law unbounded(a: Int32)\n  ensures a + 1 > a\nend\n";

fn fir_of(src: &str) -> FirModule {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

/// The module restricted to one owner (so a prove run only sees its obligations).
fn only(fir: &FirModule, owner: &str) -> FirModule {
    let mut m = fir.clone();
    m.functions.retain(|f| f.name == owner);
    m.laws.retain(|l| l.name == owner);
    m
}

/// The marker of the last `(echo "...")` in `text`.
fn marker(text: &str) -> String {
    let start = text.rfind("(echo \"").map_or(0, |i| i + 7);
    text[start..].split('"').next().unwrap_or_default().to_string()
}

/// A canned solver: answers every `check-sat` with `answer` (then `tail` and the marker
/// unless `tail` replaces it) and every `get-value` with `value` for each requested name.
fn canned(answer: &'static str, value: &'static str, tail: Option<&'static str>) -> (Spawner, Arc<AtomicU32>) {
    let spawn_count = Arc::new(AtomicU32::new(0));
    let count = Arc::clone(&spawn_count);
    let spawner: Spawner = Arc::new(move || {
        count.fetch_add(1, Ordering::SeqCst);
        let respond = move |t: &str| -> Vec<String> {
            if t.contains("(check-sat)") {
                let mut out = vec![answer.to_string()];
                out.extend(tail.map(str::to_string));
                if tail.is_none() {
                    out.push(marker(t));
                }
                out
            } else if let Some(i) = t.find("(get-value (") {
                let names = t[i + 12..].split(')').next().unwrap_or_default();
                let pairs: Vec<String> = names.split_whitespace().map(|n| format!("({n} {value})")).collect();
                vec![format!("({})", pairs.join(" ")), marker(t)]
            } else {
                Vec::new()
            }
        };
        Ok(Box::new(ScriptedTransport::new(Box::new(respond))) as Box<dyn Transport>)
    });
    (spawner, spawn_count)
}

fn engine(spawner: Spawner) -> SmtEngine {
    SmtEngine { kind: SolverKind::Z3, spawner, preamble: SolverKind::Z3.preamble() }
}

fn config(engines: Vec<SmtEngine>, bugs: EncoderBugs) -> ProveOptions {
    ProveOptions { smt: Some(SmtConfig { engines, jobs: 2, timeout: Duration::from_secs(5), bugs }), ..ProveOptions::default() }
}

fn prove(fir: &FirModule, opts: &ProveOptions) -> ProveReport {
    prove_module(ProveInput { fir, skipped: &[], laws: &[] }, None, opts)
}

/// The obligation id of the single `kind` site of `owner`.
fn site(fir: &FirModule, owner: &str, kind: SiteKind) -> String {
    let sites = fir.function(owner).map(|f| &f.sites).or_else(|| fir.law(owner).map(|l| &l.sites)).expect("owner");
    let s = sites.iter().find(|s| s.kind == kind).expect("site");
    format!("{owner}#s{}", s.id.0)
}

fn first_query(owner: &str) -> sal_prove::smt::vc::SmtQuery {
    let fir = fir_of(SRC);
    encode_owner(&fir, owner, &BvDialect, EncoderBugs::default()).expect("encode").remove(0)
}

#[test]
fn unsat_followed_by_matching_echo_is_proved() {
    let (spawner, spawn_count) = canned("unsat", "", None);
    let mut w = SolverWorker::new(spawner, SolverKind::Z3.preamble(), Duration::from_secs(1));
    let q = first_query("bump");
    assert_eq!(w.check(&q), SolverAnswer::Unsat);
    assert_eq!(w.check(&q), SolverAnswer::Unsat, "the worker is reused");
    assert_eq!((w.respawns, spawn_count.load(Ordering::SeqCst)), (0, 1));
    let fir = only(&fir_of(SRC), "bump");
    let report = prove(&fir, &config(vec![engine(canned("unsat", "", None).0)], EncoderBugs::default()));
    assert_eq!(report.verdict(&site(&fir, "bump", SiteKind::AddOverflow)), Some(&ObligationVerdict::Proved(TrustLevel::Smt1)));
    let both = config(vec![engine(canned("unsat", "", None).0), engine(canned("unsat", "", None).0)], EncoderBugs::default());
    assert_eq!(prove(&fir, &both).verdict(&site(&fir, "bump", SiteKind::AddOverflow)), Some(&ObligationVerdict::Proved(TrustLevel::Smt2)), "cross-checked");
}

#[test]
fn foreign_or_missing_marker_is_unknown_and_respawns() {
    let q = first_query("bump");
    for (tail, why) in [(Some("sal-ob-41"), "desync"), (Some("unsat"), "timeout"), (Some("\"sal-mv-0\""), "desync")] {
        let (spawner, spawn_count) = canned("unsat", "", tail);
        let mut w = SolverWorker::new(spawner, SolverKind::Z3.preamble(), Duration::from_secs(1));
        match w.check(&q) {
            SolverAnswer::Unknown(e) => assert!(e.contains(why), "{tail:?}: {e}"),
            other => panic!("{tail:?} must not be trusted, got {other:?}"),
        }
        assert_eq!(w.respawns, 1, "the desynced worker is killed");
        let _ = w.check(&q);
        assert_eq!(spawn_count.load(Ordering::SeqCst), 2, "and a fresh one is spawn_count");
    }
}

#[test]
fn stale_marker_from_an_earlier_query_is_desync() {
    let (spawner, _) = canned("unsat", "", Some("sal-ob-0"));
    let mut w = SolverWorker::new(spawner, SolverKind::Z3.preamble(), Duration::from_secs(1));
    let q = first_query("bump");
    assert_eq!(w.check(&q), SolverAnswer::Unsat, "query 0's marker is `sal-ob-0`");
    assert!(matches!(w.check(&q), SolverAnswer::Unknown(e) if e.contains("stale marker")), "query 1 must not accept `sal-ob-0`");
}

#[test]
fn silence_times_out_and_extra_answers_are_protocol_errors() {
    let silent: Spawner = Arc::new(|| Ok(Box::new(ScriptedTransport::new(Box::new(|_: &str| Vec::new()))) as Box<dyn Transport>));
    let mut w = SolverWorker::new(silent, String::new(), Duration::from_millis(50));
    assert!(matches!(w.check(&first_query("bump")), SolverAnswer::Unknown(e) if e.contains("timeout")));
    let doubled: Spawner = Arc::new(|| {
        let respond = |t: &str| if t.contains("(check-sat)") { vec!["unsat".into(), "sat".into(), marker(t)] } else { Vec::new() };
        Ok(Box::new(ScriptedTransport::new(Box::new(respond))) as Box<dyn Transport>)
    });
    let mut w = SolverWorker::new(doubled, String::new(), Duration::from_secs(1));
    assert!(matches!(w.check(&first_query("bump")), SolverAnswer::Unknown(e) if e.contains("protocol mismatch")));
    let fir = only(&fir_of(SRC), "bump");
    let crash: Spawner = Arc::new(|| Err("no such solver".to_string()));
    let report = prove(&fir, &config(vec![engine(crash)], EncoderBugs::default()));
    assert!(matches!(report.verdict(&site(&fir, "bump", SiteKind::AddOverflow)), Some(ObligationVerdict::Unknown(_))));
}

#[test]
fn sat_model_that_replays_refutes_with_counterexample() {
    let fir = only(&fir_of(SRC), "bump");
    let report = prove(&fir, &config(vec![engine(canned("sat", "#x7fffffff", None).0)], EncoderBugs::default()));
    match report.verdict(&site(&fir, "bump", SiteKind::AddOverflow)) {
        Some(ObligationVerdict::Refuted { counterexample, replay_verified: true }) => assert_eq!(counterexample, "x = 2147483647"),
        other => panic!("expected a replayed refutation, got {other:?}"),
    }
    let wrong = prove(&fir, &config(vec![engine(canned("sat", "#x00000005", None).0)], EncoderBugs::default()));
    assert!(matches!(wrong.verdict(&site(&fir, "bump", SiteKind::AddOverflow)), Some(ObligationVerdict::Unknown(e)) if e.contains("does not replay")), "a model that does not fail is never a counterexample");
    assert!(wrong.soundness_errors.is_empty());
}

#[test]
fn model_under_loop_abstraction_is_spurious_unknown() {
    let fir = only(&fir_of(SRC), "sumTo");
    let id = site(&fir, "sumTo", SiteKind::AddOverflow);
    let report = prove(&fir, &config(vec![engine(canned("sat", "#x0000000000000005", None).0)], EncoderBugs::default()));
    match report.verdict(&id) {
        Some(ObligationVerdict::Unknown(e)) => assert!(e.contains("spurious model under loop/callee abstraction"), "{e}"),
        other => panic!("the havocked accumulator must not refute, got {other:?}"),
    }
}

#[test]
fn disagreeing_solvers_with_replayed_model_are_a_soundness_error() {
    let fir = only(&fir_of(SRC), "bump");
    let engines = vec![engine(canned("unsat", "", None).0), engine(canned("sat", "#x7fffffff", None).0)];
    let report = prove(&fir, &config(engines, EncoderBugs::default()));
    assert!(report.verdict(&site(&fir, "bump", SiteKind::AddOverflow)).is_some_and(ObligationVerdict::is_refuted));
    assert_eq!(report.soundness_errors.len(), 1, "{:?}", report.soundness_errors);
}

/// Law `unbounded` traps with overflow at `a = 2147483647`.
struct OverflowAtMax;

impl CaseExecutor for OverflowAtMax {
    fn run_law(&mut self, law: &str, words: &[i64]) -> ExecOutcome {
        match (law, words) {
            ("unbounded", [a]) if *a == i64::from(i32::MAX) => ExecOutcome::Fail { trap_code: Some(1), site_id: None },
            _ => ExecOutcome::Pass,
        }
    }
}

#[test]
fn prefilter_trap_on_a_solver_unsat_site_disables_elision() {
    let fir = only(&fir_of(SRC), "unbounded");
    let laws = vec![PrefilterLaw { name: "unbounded".into(), params: vec![("a".into(), PropShape::Int(IntWidth::Int32))] }];
    let opts = config(vec![engine(canned("unsat", "", None).0)], EncoderBugs::default());
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &laws }, Some(&mut OverflowAtMax), &opts);
    assert!(!report.soundness_errors.is_empty(), "a (broken) unsat on a site the pre-filter traps on is a hard error");
    assert!(report.verdict(&site(&fir, "unbounded", SiteKind::AddOverflow)).is_some_and(ObligationVerdict::is_refuted));
    assert!(!report.is_ok());
}

fn ints(w: IntWidth, xs: &[i128]) -> Vec<Vec<FirVal>> {
    xs.iter().map(|x| vec![FirVal::Int(*x, w)]).collect()
}

const EDGES: [i128; 12] = [-2_147_483_648, -100, -99, -8, -7, -1, 0, 1, 6, 7, 99, 2_147_483_647];

#[test]
fn clean_encoders_agree_with_the_reference_interpreter() {
    let fir = fir_of(SRC);
    let shifts: Vec<Vec<FirVal>> = [0, 1, 0xffff].iter().flat_map(|x| [0, 1, 15, 16, 20, 0xffff].map(|n| vec![FirVal::Int(*x, IntWidth::UInt16), FirVal::Int(n, IntWidth::UInt16)])).collect();
    let cases = [("shr", shifts), ("guarded", ints(IntWidth::Int32, &EDGES)), ("bump", ints(IntWidth::Int32, &EDGES)), ("remLaw", ints(IntWidth::Int32, &EDGES)), ("unbounded", ints(IntWidth::Int32, &EDGES))];
    for (owner, inputs) in &cases {
        let (bad, compared) = differential_check(&fir, owner, &BvDialect, EncoderBugs::default(), inputs).expect("encode");
        assert!(bad.is_empty() && compared > 0, "{owner}: {bad:?} ({compared} compared)");
    }
    for owner in ["bump", "unbounded"] {
        let (bad, compared) = differential_check(&fir, owner, &LiaDialect, EncoderBugs::default(), &ints(IntWidth::Int32, &EDGES)).expect("lia");
        assert!(bad.is_empty() && compared > 0, "LIA {owner}: {bad:?}");
    }
}

#[test]
fn red_team_encoders_are_caught() {
    let fir = fir_of(SRC);
    let shifts: Vec<Vec<FirVal>> = [16, 20].iter().map(|n| vec![FirVal::Int(1, IntWidth::UInt16), FirVal::Int(*n, IntWidth::UInt16)]).collect();
    let planted = [
        ("remLaw", EncoderBugs { euclid_div: true, ..EncoderBugs::default() }, ints(IntWidth::Int32, &EDGES)),
        ("shr", EncoderBugs { mod_width_shift: true, ..EncoderBugs::default() }, shifts),
        ("guarded", EncoderBugs { eager_and: true, ..EncoderBugs::default() }, ints(IntWidth::Int32, &EDGES)),
    ];
    for (owner, bugs, inputs) in &planted {
        let (bad, _) = differential_check(&fir, owner, &BvDialect, *bugs, inputs).expect("encode");
        assert!(!bad.is_empty(), "{owner}: the planted {bugs:?} went unnoticed");
    }
    let law = only(&fir, "remLaw");
    let opts = config(vec![engine(canned("sat", "#xffffffff", None).0)], EncoderBugs { euclid_div: true, ..EncoderBugs::default() });
    let report = prove(&law, &opts);
    assert!(matches!(report.verdict(&site(&law, "remLaw", SiteKind::Ensures)), Some(ObligationVerdict::Unknown(e)) if e.contains("encoding mismatch")), "the replay tripwire rejects `a = -1` under Euclidean `%`");
}

#[test]
fn live_solvers_when_installed() {
    let Some(found) = common::require_any_solver_or_skip(&[SolverKind::Bitwuzla, SolverKind::Z3]) else {
        return;
    };
    let fir = fir_of(SRC);
    for info in found {
        let opts = config(vec![SmtEngine { kind: info.kind, spawner: process_spawner(&info), preamble: info.kind.preamble() }], EncoderBugs::default());
        let report = prove(&fir, &opts);
        eprintln!("live {:?} {}:\n{}", info.kind, info.version, report.render_human());
        assert_eq!(report.verdict(&site(&fir, "remLaw", SiteKind::Ensures)), Some(&ObligationVerdict::Proved(TrustLevel::Smt1)), "{}", report.render_human());
        assert!(matches!(report.verdict(&site(&fir, "bump", SiteKind::AddOverflow)), Some(ObligationVerdict::Refuted { replay_verified: true, .. })));
        assert!(matches!(report.verdict(&site(&fir, "shr", SiteKind::ShiftCount)), Some(ObligationVerdict::Refuted { .. })));
        assert!(report.soundness_errors.is_empty(), "{:?}", report.soundness_errors);
    }
}

/// Red-team #3 P1-2: law `sqPositive`'s harness traps (`Overflow`) inside helper `sq`.
const LAW_ATTR_SRC: &str = "function sq(x: Int32) returns Int32\n  return x * x\nend\n\
law sqPositive(x: Int32)\n  requires x > 50000 and x < 2000000000\n  ensures sq(x) > 0 and x + 1 > 0\nend\n";

/// The JIT harness of `sqPositive`: discards outside its domain, traps in `sq` inside it.
struct TrapsInHelper;

impl CaseExecutor for TrapsInHelper {
    fn run_law(&mut self, law: &str, words: &[i64]) -> ExecOutcome {
        match (law, words) {
            ("sqPositive", [x]) if *x > 50_000 && *x < 2_000_000_000 => ExecOutcome::Fail { trap_code: Some(1), site_id: None },
            _ => ExecOutcome::Discard,
        }
    }
}

#[test]
fn prefilter_never_blames_the_law_for_a_helper_trap() {
    let fir = fir_of(LAW_ATTR_SRC);
    let laws = vec![PrefilterLaw { name: "sqPositive".into(), params: vec![("x".into(), PropShape::Int(IntWidth::Int32))] }];
    let report = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &laws }, Some(&mut TrapsInHelper), &ProveOptions::default());
    let add = site(&fir, "sqPositive", SiteKind::AddOverflow);
    assert!(!report.verdict(&add).is_some_and(ObligationVerdict::is_refuted), "`sq`'s MulOverflow is not `{add}`: {}", report.render_human());
    assert!(report.soundness_errors.is_empty(), "no spurious soundness error: {:?}", report.soundness_errors);
    assert!(report.failures.iter().any(|f| f.contains("sqPositive") && f.contains("called helper")), "the law failure is still reported: {:?}", report.failures);
    let x = [FirVal::Int(50_001, IntWidth::Int32)];
    let law_site = fir.law("sqPositive").and_then(|l| l.sites.iter().find(|s| s.kind == SiteKind::AddOverflow)).expect("site");
    assert_eq!(replay_fir(&fir, "sqPositive", law_site, &x), Some(false), "the FIR replay traps in `sq`, not at the law's site");
    let law = &laws[0];
    assert_eq!(replay_jit(&mut TrapsInHelper, &fir, law, law_site, &x), None, "a bare harness trap cannot confirm a law site");
}

/// Red-team #3 P1-3: caller `f`'s `r + 1` and callee `g`'s `x * x` are both site `s0`.
const REPLAY_ATTR_SRC: &str = "function g(x: Int) returns Int\n  ensures result >= 0\n  return x * x\nend\n\
function f(x: Int) returns Int\n  requires x > 3037000500\n  let r = g(x)\n  return r + 1\nend\n";

#[test]
fn a_callee_trap_never_verifies_the_callers_refutation() {
    let fir = fir_of(REPLAY_ATTR_SRC);
    let find = |owner: &str, kind: SiteKind| fir.function(owner).and_then(|f| f.sites.iter().find(|s| s.kind == kind)).cloned().expect("site");
    let (f_add, g_mul) = (find("f", SiteKind::AddOverflow), find("g", SiteKind::MulOverflow));
    assert_eq!(f_add.id, g_mul.id, "the attack needs equal per-function site ids");
    let x = [FirVal::Int(3_037_000_501, IntWidth::Int64)];
    assert_eq!(replay_fir(&fir, "f", &f_add, &x), Some(false), "`g#s0` trapping does not reproduce `f#s0`");
    assert_eq!(replay_fir(&fir, "g", &g_mul, &x), Some(true), "it does reproduce `g#s0` itself");
    let report = prove(&fir, &config(vec![engine(canned("sat", "#x00000000b504f335", None).0)], EncoderBugs::default()));
    let id = site(&fir, "f", SiteKind::AddOverflow);
    assert!(matches!(report.verdict(&id), Some(ObligationVerdict::Unknown(_))), "`{id}` must stay unknown: {}", report.render_human());
}
