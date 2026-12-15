//! Phase 1.1.1: replay Quint ITF traces of `models/sal_closures_regions.qnt` and
//! `models/sal_crypto_policy.qnt` through the executable Lean oracle (`sal-lean-oracle`), and
//! cross-check every planted negative bug against both Lean and `sal_core::check_module`.

#![cfg(unix)]
#![forbid(unsafe_code)]
#![warn(clippy::pedantic)]

mod common;

use sal_burnin::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use sal_core::{check_module, parse_module};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::OnceLock;
use std::time::Duration;

/// A Lean oracle query and the exact verdict line it must produce.
type Case = (String, String);

const SAMPLES: usize = 20;
const KEMS: [&str; 3] = ["ML-KEM-768", "X25519MLKEM768", "X25519"];
const SIGS: [&str; 3] = ["ML-DSA-65", "SLH-DSA", "Ed25519"];
const LIVE_RUN: &str = "--seed=0x1234 --max-samples=20 --max-steps=15 --n-traces=20";
const BUG_RUN: &str = "--seed=0x22 --max-samples=500 --max-steps=40 --n-traces=1";

fn workspace() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn succeeds(cmd: &mut Command) -> bool {
    let status = cmd.stdout(Stdio::null()).status();
    status.is_ok_and(|s| s.success())
}

/// The Lean oracle (Lake-built on first use) when `quint` is installed too; else skip.
fn live_tools() -> Option<LeanBatchOracle> {
    static READY: OnceLock<bool> = OnceLock::new();
    let ready = *READY.get_or_init(|| {
        let quint = succeeds(Command::new("quint").arg("--version"));
        let mut lake = Command::new("lake");
        lake.args(["build", "sal-lean-oracle"]);
        lake.current_dir(workspace().join("proofs"));
        let found = || LeanBatchOracle::discover().is_ok();
        quint && (found() || (succeeds(&mut lake) && found()))
    });
    if !ready {
        eprintln!("SKIP: `quint` or `sal-lean-oracle` (lake build sal-lean-oracle) missing");
        return None;
    }
    let oracle = LeanBatchOracle::discover().expect("sal-lean-oracle");
    Some(oracle.with_timeout(Duration::from_mins(1)))
}

/// Run `quint run` on a model and parse every ITF trace it writes; the temp dir is
/// RAII-dropped. A planted-bug model must violate `invariant`, yielding one counterexample.
fn quint_traces(model: &str, invariant: &str, bug: bool) -> Vec<Vec<Value>> {
    let dir = common::make_temp_dir("quint_itf");
    let itf = dir.0.join("t{seq}.itf.json");
    let mut cmd = Command::new("quint");
    cmd.current_dir(workspace().join("models"));
    cmd.args(["run", model, "--init=init", "--step=step", "--n-threads=1"]);
    cmd.args(if bug { BUG_RUN } else { LIVE_RUN }.split(' '));
    cmd.arg(format!("--invariant={invariant}"));
    cmd.arg(format!("--out-itf={}", itf.display()));
    let out = cmd.output().expect("run quint");
    let log = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.success(), !bug, "{model} {invariant}:\n{log}");
    let entries = std::fs::read_dir(&dir.0).expect("ITF dir");
    let mut paths: Vec<PathBuf> = entries.map(|e| e.expect("ITF").path()).collect();
    paths.sort();
    let parse = |path: &PathBuf| -> Vec<Value> {
        let text = std::fs::read_to_string(path).expect("read ITF");
        let itf: Value = serde_json::from_str(&text).expect("parse ITF");
        itf["states"].as_array().cloned().unwrap_or_default()
    };
    let traces: Vec<Vec<Value>> = paths.iter().map(parse).collect();
    let empty = traces.is_empty() || traces.iter().any(Vec::is_empty);
    assert!(!empty, "{model}: missing ITF states");
    traces
}

fn int(v: &Value) -> i64 {
    let big = v["#bigint"].as_str().and_then(|s| s.parse().ok());
    big.or_else(|| v.as_i64()).expect("ITF integer")
}

/// Elements of an ITF `#set` or list (absent fields are empty).
fn items(v: &Value) -> &[Value] {
    let elems = v.get("#set").unwrap_or(v).as_array();
    elems.map_or(&[], Vec::as_slice)
}

fn tag(v: &Value) -> &str {
    v["tag"].as_str().expect("ITF variant")
}

/// `OK:1` when `ok`, else the named fault.
fn case(query: impl Into<String>, ok: bool, fault: &str) -> Case {
    let fault = format!("FAULT:{fault}");
    (query.into(), if ok { "OK:1".into() } else { fault })
}

/// An `mvs` query over the live captures, expecting Quint's own `InvCaptureExclusivity`.
fn capture_case(world: &Value) -> Option<Case> {
    let capture: fn(&Value) -> (i64, &str) = |c| (int(&c["loc"]), tag(&c["mode"]));
    let caps: Vec<(i64, &str)> = items(&world["captures"]).iter().map(capture).collect();
    let on = |loc: &i64| caps.iter().filter(|(other, _)| other == loc).count();
    let exclusive = caps.iter().all(|(l, m)| *m == "Read" || on(l) == 1);
    let arg = |(loc, mode): &(i64, &str)| format!("{}:loc{loc}", mode.to_ascii_lowercase());
    let args: Vec<String> = caps.iter().map(arg).collect();
    let query = format!("mvs {}", args.join(" "));
    (!args.is_empty()).then(|| case(query, exclusive, "aliasConflict"))
}

#[derive(Default)]
struct Obligation {
    id: Option<String>,
    live: bool,
    owner: Vec<String>,
    finished: usize,
}

/// Linear `must` lifecycle replay: each ownership change of a minted resource (mint, send,
/// deliver, `captureMust`, cancel-to-heir) finishes the old obligation with `take` and
/// `create`s a new one; `consumeMust`, `invokeClosure` and finalization `consume` it.
#[derive(Default)]
struct MustReplay {
    ops: Vec<String>,
    res: BTreeMap<i64, Obligation>,
    next: usize,
}

impl MustReplay {
    /// Replay one more state and return the lifecycle query for the trace so far.
    fn advance(&mut self, world: &Value) -> Option<String> {
        let mut owners: BTreeMap<i64, Vec<String>> = BTreeMap::new();
        let mut own = |r: &Value, who: String| owners.entry(int(r)).or_default().push(who);
        for h in items(&world["held"]) {
            own(&h["res"], format!("task{}", int(&h["task"])));
        }
        for m in items(&world["captured"]) {
            own(&m["res"], format!("closure{}", int(&m["closure"])));
        }
        for t in items(&world["inTransit"]) {
            let route = format!("send{}to{}", int(&t["src"]), int(&t["dst"]));
            own(&t["res"], route);
        }
        let mut done: BTreeMap<i64, usize> = BTreeMap::new();
        let ended = [&world["consumed"], &world["finalized"]];
        for r in ended.into_iter().flat_map(items) {
            *done.entry(int(r)).or_default() += 1;
        }
        let mut all: BTreeSet<i64> = items(&world["minted"]).iter().map(int).collect();
        all.extend(owners.keys().chain(done.keys()));
        for r in all {
            let owner = owners.remove(&r).unwrap_or_default();
            let ob = self.res.entry(r).or_default();
            if !owner.is_empty() && owner != ob.owner {
                if let Some(id) = ob.id.as_ref().filter(|_| ob.live) {
                    self.ops.push(format!("take:{id}"));
                }
                let id = format!("r{r}n{}", self.next);
                self.next += 1;
                self.ops.push(format!("create:{id}"));
                (ob.id, ob.live) = (Some(id), true);
            }
            let finished = done.get(&r).copied().unwrap_or(0);
            for _ in ob.finished..finished {
                let id = ob.id.as_deref().unwrap_or("unminted");
                self.ops.push(format!("consume:{id}"));
                ob.live = false;
            }
            ob.finished = ob.finished.max(finished);
            ob.owner = owner;
        }
        self.query()
    }

    /// The lifecycle so far, closed by consuming each obligation some owner still holds.
    fn query(&self) -> Option<String> {
        let mut ops = self.ops.clone();
        let open = |ob: &&Obligation| ob.live && !ob.owner.is_empty();
        for ob in self.res.values().filter(open) {
            ops.extend(ob.id.iter().map(|id| format!("consume:{id}")));
        }
        (!ops.is_empty()).then(|| format!("must {}", ops.join(" ")))
    }
}

fn effect_csv(effects: &[&str]) -> String {
    let csv = effects.join(",");
    if csv.is_empty() { "none".into() } else { csv }
}

fn frame_effects(frame: &Value) -> Vec<&str> {
    let names = items(&frame["effects"]).iter();
    names.filter_map(Value::as_str).collect()
}

/// `effect` cases: each performed effect vs every active frame, each frame vs its caller.
fn effect_cases(world: &Value) -> Vec<Case> {
    let mut pairs = Vec::new();
    for event in items(&world["effectLog"]) {
        let effect = event["effect"].as_str().unwrap_or_default();
        for frame in items(&event["frames"]) {
            pairs.push((frame_effects(frame), vec![effect]));
        }
    }
    for pair in items(&world["stack"]).windows(2) {
        pairs.push((frame_effects(&pair[0]), frame_effects(&pair[1])));
    }
    let to_case = |(caller, callee): (Vec<&str>, Vec<&str>)| {
        let within = callee.iter().all(|e| caller.contains(e));
        let query = format!("effect {} {}", effect_csv(&caller), effect_csv(&callee));
        case(query, within, "effectViolation")
    };
    pairs.into_iter().map(to_case).collect()
}

fn post_quantum(kem: &str, sig: &str) -> bool {
    kem != "X25519" && sig != "Ed25519"
}

/// Every accepted handshake `(policy, kem, sig)` of a crypto trace, each exactly once.
fn handshakes(trace: &[Value]) -> Vec<(&'static str, String, String)> {
    let (mut seen, mut out) = (0, Vec::new());
    for state in trace {
        let accepted = items(&state["crypto"]["accepted"]);
        for h in accepted.get(seen..).unwrap_or_default() {
            let policy = match tag(&h["policy"]) {
                "PostQuantumStrict" => "strict",
                "HybridPreferred" => "hybrid",
                other => panic!("unknown Quint policy {other}"),
            };
            let suite = |key: &str| h["suite"][key].as_str().unwrap_or_default().to_owned();
            out.push((policy, suite("kem"), suite("sig")));
        }
        seen = accepted.len();
    }
    out
}

/// `policy` cases for accepted handshakes: Lean must agree with `PostQuantumStrict`'s rule.
fn policy_cases(accepted: &[(&str, String, String)]) -> Vec<Case> {
    let lone = |(p, kem, sig): &(&str, String, String)| {
        let admitted = *p == "hybrid" || post_quantum(kem, sig);
        let query = format!("policy {p} {kem} {sig}");
        case(query, admitted, "downgradeRejected")
    };
    accepted.iter().map(lone).collect()
}

/// Assert every case's exact verdict in one `LeanBatchOracle` batch; returns the fault count.
fn assert_verdicts(oracle: &LeanBatchOracle, cases: &[Case]) -> usize {
    let queries: Vec<&str> = cases.iter().map(|c| c.0.as_str()).collect();
    let results = oracle.run_batch(&queries).expect("Lean batch");
    for ((query, want), got) in cases.iter().zip(results) {
        let got = match got {
            LeanOracleResult::Value(value) => format!("OK:{value}"),
            LeanOracleResult::Fault(kind) => format!("FAULT:{kind}"),
        };
        assert_eq!(&got, want, "Lean disagrees with Quint on `{query}`");
    }
    cases.iter().filter(|c| c.1.starts_with("FAULT:")).count()
}

#[test]
fn closures_regions_traces_replay_against_lean() {
    let Some(oracle) = live_tools() else { return };
    let traces = quint_traces("sal_closures_regions.qnt", "InvAll", false);
    assert_eq!(traces.len(), SAMPLES);
    let (mut cases, mut states) = (Vec::new(), 0);
    for trace in &traces {
        let mut must = MustReplay::default();
        for state in trace {
            let world = &state["world"];
            states += 1;
            cases.extend(capture_case(world));
            cases.extend(must.advance(world).map(|query| case(query, true, "")));
            cases.extend(effect_cases(world));
        }
    }
    assert_eq!(assert_verdicts(&oracle, &cases), 0, "a sound state faulted");
    let count = |kind: &str| cases.iter().filter(|c| c.0.starts_with(kind)).count();
    let (mvs, must, effect) = (count("mvs "), count("must "), count("effect "));
    eprintln!("closures: {SAMPLES} traces, {states} states: {mvs} mvs/{must} must/{effect} effect");
    assert!(mvs * must * effect > 0, "a checker went unexercised");
}

#[test]
fn crypto_policy_traces_replay_against_lean() {
    let Some(oracle) = live_tools() else { return };
    let traces = quint_traces("sal_crypto_policy.qnt", "InvAll", false);
    assert_eq!(traces.len(), SAMPLES);
    let accepted: Vec<_> = traces.iter().flat_map(|t| handshakes(t)).collect();
    assert!(!accepted.is_empty(), "no Quint trace accepted a handshake");
    let mut cases = policy_cases(&accepted);
    for (policy, kem, sig) in &accepted {
        let selected = format!("OK:{kem}:{sig}");
        if *policy == "strict" {
            // Strict negotiation skips classical and `compat` offers ahead of the accepted one.
            let offers = format!("X25519:Ed25519 {kem}:Ed25519 {kem}:{sig}");
            cases.push((format!("policy_list strict {offers}"), selected.clone()));
        }
        cases.push((format!("policy_list {policy} {kem}:{sig}"), selected));
    }
    // Exhaustively: `PostQuantumStrict` admits exactly the post-quantum suites; hybrid all nine.
    for (kem, sig) in KEMS.iter().flat_map(|k| SIGS.iter().map(move |s| (k, s))) {
        let strict = format!("policy strict {kem} {sig}");
        cases.push(case(strict, post_quantum(kem, sig), "downgradeRejected"));
        cases.push(case(format!("policy hybrid {kem} {sig}"), true, ""));
    }
    let faults = assert_verdicts(&oracle, &cases);
    assert_eq!(faults, 5, "strict rejects just the 5 classical suites");
    let strict = accepted.iter().filter(|h| h.0 == "strict").count();
    let (n, total) = (accepted.len(), cases.len());
    eprintln!("crypto: {SAMPLES} traces, {n} handshakes ({strict} strict), {total} cases");
}

/// Quint's own counterexample for each planted bug, replayed through the same translators.
#[test]
fn planted_bug_counterexamples_rejected_by_lean() {
    let Some(oracle) = live_tools() else { return };
    let bug = |model, invariant| quint_traces(model, invariant, true).remove(0);
    let alias = bug("sal_closures_alias_bug.qnt", "InvCaptureExclusivity");
    let world_case = |s: &Value| capture_case(&s["world"]);
    let mvs: Vec<Case> = alias.iter().filter_map(world_case).collect();
    let last_mvs = mvs.last().map(|c| c.1.as_str());
    assert_eq!(last_mvs, Some("FAULT:aliasConflict"));
    let mut replay = MustReplay::default();
    let mut must = Vec::new();
    for state in bug("sal_cancel_must_bug.qnt", "InvMustConservation") {
        let query = replay.advance(&state["world"]);
        must.extend(query.map(|query| case(query, true, "")));
    }
    must.last_mut().expect("must ops").1 = "FAULT:unconsumedMust".into();
    let poly = bug("sal_effect_poly_bug.qnt", "InvEffectPolymorphism");
    let effects = effect_cases(&poly.last().expect("poly state")["world"]);
    let violated = effects.iter().any(|c| c.1 == "FAULT:effectViolation");
    assert!(violated, "{effects:?}");
    let downgrade = bug("sal_crypto_downgrade_bug.qnt", "InvStrictNoDowngrade");
    let policy = policy_cases(&handshakes(&downgrade));
    let rejected = policy.iter().any(|c| c.1 == "FAULT:downgradeRejected");
    assert!(rejected, "{policy:?}");
    let all = [&mvs[..], &must[..], &effects[..], &policy[..]].concat();
    let faults = assert_verdicts(&oracle, &all);
    let counts = [mvs.len(), must.len(), effects.len(), policy.len()];
    eprintln!("planted bugs: {counts:?} mvs/must/effect/policy cases, {faults} faults");
}

/// Minimal adversarial ITF-shaped traces for each planted bug, independent of Quint's search.
#[test]
fn synthesized_bug_traces_rejected_by_lean() {
    let Some(oracle) = live_tools() else { return };
    let cap = |c, loc, mode| json!({"closure": c, "loc": loc, "mode": {"tag": mode}});
    let captures = |caps: [Value; 2]| capture_case(&json!({ "captures": caps }));
    let replay = |states: &[Value]| {
        let mut must = MustReplay::default();
        for world in states {
            must.advance(world);
        }
        must.query().expect("must ops")
    };
    let held = |task: i64| json!({"minted": [1], "held": [{"task": task, "res": 1}]});
    // `sal_cancel_must_bug`: cancelling the receiver drops the in-flight `must` transfer.
    let sending = json!({"minted": [1], "inTransit": [{"res": 1, "src": 1, "dst": 3}]});
    let leaked = replay(&[held(1), sending, json!({ "minted": [1] })]);
    let consumed = |n: usize| json!({"minted": [1], "consumed": vec![1; n]});
    let twice = replay(&[held(0), consumed(1), consumed(2)]);
    // `sal_effect_poly_bug`: the `map(logCb)` frame dropped the callback's `log` effect.
    let frame = |fx: &[&str]| json!({ "effects": fx });
    let frames = [frame(&["alloc", "io", "log", "net"]), frame(&[])];
    let poly = json!({"effectLog": [{"effect": "log", "frames": frames}]});
    let mut cases = effect_cases(&poly);
    cases.extend(captures([cap(0, 0, "Edit"), cap(1, 0, "Read")]));
    cases.extend(captures([cap(0, 2, "Take"), cap(1, 2, "Edit")]));
    cases.extend(captures([cap(0, 1, "Read"), cap(1, 1, "Read")]));
    let list = "policy_list strict X25519:Ed25519 X25519MLKEM768:Ed25519";
    for (query, fault) in [
        (leaked.as_str(), "unconsumedMust"),
        (twice.as_str(), "doubleConsume"),
        ("policy strict X25519 Ed25519", "downgradeRejected"),
        ("policy strict X25519MLKEM768 Ed25519", "downgradeRejected"),
        (list, "downgradeRejected"),
        ("secret 1 net", "secretLeak"),
    ] {
        cases.push(case(query, false, fault));
    }
    assert_eq!(assert_verdicts(&oracle, &cases), 9, "{cases:?}");
}

/// `[planted bug, sal-core diagnostic, buggy text, fixed text, buggy program]`.
#[rustfmt::skip]
const BUG_PROGRAMS: [[&str; 5]; 5] = [
    ["sal_closures_alias_bug", "MVS aliasing violation",
     "return bump(edit c, c.v)", "let seen = c.v\n return bump(edit c, seen)",
     "record Cell\n v: Int\nend\nfunction bump(edit c: Cell, seen: Int) returns Int do\n c.v = c.v + seen\n return c.v\nend\nfunction alias() returns Int do\n let mut c = Cell(v: 1)\n return bump(edit c, c.v)\nend\n"],
    ["sal_cancel_must_bug/unconsumedMust", "linear `must` value", "return 0", "return send(take t)",
     "must record Ticket\n id: Int\nend\nextern function send(take t: Ticket) returns Int effects [ffi]\nfunction cancel(flag: Bool) returns Int effects [ffi] do\n let t = Ticket(id: 1)\n if flag\n  return send(take t)\n end\n return 0\nend\n"],
    ["sal_cancel_must_bug/doubleConsume", "use of moved value", " let first = finish(take t)\n", "",
     "must record Ticket\n id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction twice() returns Int effects [ffi] do\n let t = Ticket(id: 1)\n let first = finish(take t)\n return finish(take t)\nend\n"],
    ["sal_crypto_downgrade_bug", "information-flow violation", "[net]", "[alloc]",
     "function x25519Send(key: Secret<Int>) returns Unit effects [net] do\n return\nend\nfunction strictHandshake(key: Secret<Int>) returns Unit effects [net] do\n x25519Send(key)\n return\nend\n"],
    ["sal_effect_poly_bug", "effect violation", "Unit do", "Unit effects [log] do",
     "function logLine(x: Int) returns Unit effects [log] do\n return\nend\nfunction logCb(x: Int) returns Unit effects [log] do\n logLine(x)\n return\nend\nfunction map(x: Int) returns Unit do\n logCb(x)\n return\nend\n"],
];

#[test]
fn planted_bug_programs_rejected_by_sal_core() {
    for [bug, needle, from, to, buggy] in BUG_PROGRAMS {
        let parse = |src: &str| parse_module(src).expect(bug);
        let err = check_module(&parse(buggy)).expect_err(bug);
        let found = err.diagnostics.iter().any(|d| d.message.contains(needle));
        assert!(found, "{bug}: want `{needle}`: {:?}", err.diagnostics);
        let fixed = buggy.replace(from, to);
        assert_ne!(fixed, buggy, "{bug}: fix did not apply");
        let fixed = check_module(&parse(&fixed));
        assert!(fixed.is_ok(), "{bug}: fixed rejected: {fixed:?}");
    }
}
