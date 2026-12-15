//! Phase 1.1.1 Track E: differential conformance between `sal_core::check_module` and the
//! executable Lean 4 checker oracle (`sal-lean-oracle`). Each case is a real SAL program plus the
//! equivalent Lean query; both must agree on accept/reject for MVS aliasing, linear `must`
//! obligations, `Secret<T>` flow, and effect budgets. `CryptoPolicy` negotiation (`policy`,
//! `policy_list`) is checked through `LeanBatchOracle` against the `negotiate` reference model.

#![cfg(unix)]
#![forbid(unsafe_code)]
#![warn(clippy::pedantic)]

use sal_burnin::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use sal_burnin::rng::Rng;
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::time::Duration;

/// A Lean query, its SAL program, and (for targeted cases) the exact expected Lean verdict.
struct Case(String, String, Option<&'static str>);

/// The Lean oracle. On Linux it is Lake-built on first use and must exist; elsewhere a missing
/// executable skips the suite.
fn oracle() -> Option<LeanBatchOracle> {
    match LeanBatchOracle::discover_or_build() {
        Ok(oracle) => Some(oracle.with_timeout(Duration::from_mins(1))),
        Err(error) => {
            let linux = cfg!(target_os = "linux");
            assert!(!linux, "`lake build sal-lean-oracle` failed in proofs/: {error}");
            eprintln!("SKIP: sal-lean-oracle missing (run `lake build sal-lean-oracle` in proofs/)");
            None
        }
    }
}

/// `sal-core`'s verdict: `Ok`, or its diagnostics, one per line.
fn core_verdict(source: &str) -> Result<(), String> {
    let module = parse_module(source)
        .unwrap_or_else(|error| panic!("generated SAL must parse: {error:?}\n{source}"));
    check_module(&module).map_err(|error| {
        let messages = error.diagnostics.iter().map(|d| d.message.as_str());
        messages.collect::<Vec<_>>().join("\n")
    })
}

/// Per suite, the `sal-core` diagnostic categories a rejection may carry. Every diagnostic must
/// match one, so an unrelated checker error can never pass for an agreeing rejection.
fn categories(suite: &str) -> &'static [&'static str] {
    match suite {
        "mvs" => &["MVS aliasing", "`take` field path", "use of moved value"],
        "must" => &["must", "moved", "unknown"],
        "secret" => &["information-flow", "Secret", "mismatch", "Bool"],
        "effect" => &["effect violation"],
        _ => &[],
    }
}

/// Run every case through both checkers and assert zero divergences, at least `min` cases, that
/// both verdicts occur at least `min / 10` times, and that every rejection is in-category.
fn differential(suite: &str, faults: &str, cases: &[Case], min: usize) {
    let core = cases.iter().map(|c| core_verdict(&c.1)).collect::<Vec<_>>();
    let accepted = core.iter().filter(|v| v.is_ok()).count();
    let floor = min / 10;
    assert!(cases.len() >= min && accepted >= floor && accepted + floor <= cases.len());
    let in_category = |d: &str| categories(suite).iter().any(|needle| d.contains(needle));
    for (Case(_, source, _), core) in cases.iter().zip(&core) {
        let off = core.as_ref().err().filter(|d| !d.lines().all(in_category));
        assert!(off.is_none(), "{suite}: off-category {off:?}\n{source}");
    }
    let Some(oracle) = oracle() else { return };
    let queries = cases.iter().map(|c| c.0.as_str()).collect::<Vec<_>>();
    let verdicts = oracle.run_batch(&queries).expect("Lean oracle batch");
    let mut divergences = Vec::new();
    for ((Case(query, source, expect), verdict), core) in cases.iter().zip(&verdicts).zip(&core) {
        let lean = match verdict {
            LeanOracleResult::Value(value) if value == "1" => "1",
            LeanOracleResult::Fault(kind) if faults.split(' ').any(|f| f == kind) => kind.as_str(),
            other => panic!("{suite}: unexpected Lean verdict {other:?} for `{query}`"),
        };
        let core = core.is_ok();
        if (lean == "1") != core || expect.is_some_and(|want| want != lean) {
            divergences.push(format!(
                "`{query}`: lean={lean} sal-core-accepts={core} expected={expect:?}\n{source}"
            ));
        }
    }
    assert!(
        divergences.is_empty(),
        "{suite}: {} of {} cases diverge:\n{}",
        divergences.len(),
        cases.len(),
        divergences.join("\n")
    );
    eprintln!("{suite}: {} differential cases, 0 divergences", cases.len());
}

// ---------------------------------------------------------------- MVS aliasing

const MVS_PRELUDE: &str = "record Bank\n low: Int\n high: Int\nend\nrecord Leaf\n a: Int\n b: Int\nend\nrecord Outer\n left: Leaf\n right: Leaf\nend\n";

const MVS_PATHS: &str = "bank bank.low bank.high outer outer.left outer.right outer.left.a outer.left.b outer.right.a outer.right.b";

fn mvs_type(path: &str) -> &'static str {
    match path.split('.').count() {
        1 if path == "bank" => "Bank",
        1 => "Outer",
        2 if path.starts_with("outer") => "Leaf",
        _ => "Int",
    }
}

fn mvs_case(args: &[(&str, &str)], expect: Option<&'static str>) -> Case {
    // `read` is the default argument mode and has no keyword.
    let keyword = |mode: &str| format!("{mode} ").replace("read ", "");
    let (mut params, mut call) = (Vec::new(), Vec::new());
    let mut query = String::from("mvs");
    for (index, (mode, path)) in args.iter().enumerate() {
        params.push(format!("{}p{index}: {}", keyword(mode), mvs_type(path)));
        call.push(format!("{}{path}", keyword(mode)));
        write!(query, " {mode}:{path}").expect("write to String");
    }
    let source = format!(
        "{MVS_PRELUDE}extern function probe({}) returns Unit effects [ffi]\nfunction subject() returns Unit effects [ffi] do\n let mut bank = Bank(low: 1, high: 2)\n let mut outer = Outer(left: Leaf(a: 1, b: 2), right: Leaf(a: 3, b: 4))\n probe({})\n return\nend\n",
        params.join(", "),
        call.join(", ")
    );
    Case(query, source, expect)
}

#[rustfmt::skip]
const MVS_TARGETED: [(&[(&str, &str)], &str); 16] = [
    (&[("edit", "bank.low"), ("edit", "bank.high")], "1"),
    (&[("edit", "outer.left.a"), ("edit", "outer.right.b")], "1"),
    (&[("edit", "outer.left.a"), ("edit", "outer.left.b")], "1"),
    (&[("read", "bank"), ("read", "bank.low")], "1"),
    (&[("take", "bank"), ("edit", "outer.left")], "1"),
    (&[("edit", "bank.low"), ("read", "bank")], "aliasConflict"),
    (&[("edit", "bank"), ("edit", "bank.low")], "aliasConflict"),
    (&[("edit", "bank.low"), ("edit", "bank.low")], "aliasConflict"),
    (&[("edit", "outer.left"), ("read", "outer.left.a")], "aliasConflict"),
    (&[("take", "bank"), ("read", "bank.high")], "aliasConflict"),
    (&[("take", "bank"), ("edit", "bank.low")], "aliasConflict"),
    (&[("take", "outer"), ("take", "outer")], "aliasConflict"),
    (&[("read", "bank.high"), ("take", "bank")], "aliasConflict"),
    (&[("edit", "bank.low"), ("take", "bank")], "aliasConflict"),
    (&[("take", "bank.low"), ("edit", "bank.high")], "partialMove"),
    (&[("read", "outer"), ("take", "outer.left.a")], "partialMove"),
];

#[test]
fn mvs_aliasing_matches_lean() {
    let mut cases = MVS_TARGETED
        .iter()
        .map(|(args, expect)| mvs_case(args, Some(expect)))
        .collect::<Vec<_>>();
    let paths = MVS_PATHS.split(' ').collect::<Vec<_>>();
    // Bias toward `read`/`edit` so that accepted programs stay common, and weight `take` toward
    // the roots `bank`/`outer` so valid and conflicting whole moves stay common too.
    let modes = ["read", "read", "edit", "edit", "take"];
    let takes = [&paths[..], &["bank", "outer", "bank", "outer"]].concat();
    let mut rng = Rng::new(0x5a1_a11a5);
    for _ in 0..160 {
        let args = (0..2 + rng.range(3))
            .map(|_| match modes[rng.range(5)] {
                "take" => ("take", takes[rng.range(takes.len())]),
                mode => (mode, paths[rng.range(paths.len())]),
            })
            .collect::<Vec<_>>();
        cases.push(mvs_case(&args, None));
    }
    differential("mvs", "aliasConflict partialMove", &cases, 100);
}

// ---------------------------------------------------------------- linear `must`

const MUST_PRELUDE: &str = "must record Ticket\n id: Int\nend\nextern function openTx() returns Ticket effects [ffi]\nextern function consume(take t: Ticket) returns Unit effects [ffi]\nextern function stash(take t: Ticket) returns Unit effects [ffi]\nextern function peek(t: Ticket) returns Int effects [ffi]\n";

/// No `duplicateMust`: Lean ids name obligations, created once, but a SAL `let` may re-bind a
/// consumed local's name. No case re-creates an id, so that fault would be a harness bug.
const MUST_FAULTS: &str = "unknownId useAfterMove doubleConsume linearCopy unconsumedMust";

/// `create:<id>` binds a fresh `t<id>`; `take` moves it into an extern, `use` reads it.
fn must_stmt(op: &str, index: usize) -> String {
    match op.split_once(':') {
        Some(("create", id)) => format!("let {id} = openTx()"),
        Some(("consume", id)) => format!("consume(take {id})"),
        Some(("take", id)) => format!("stash(take {id})"),
        Some(("use", id)) => format!("let r{index} = peek({id})"),
        _ => "openTx()".to_owned(),
    }
}

fn must_case(ops: &str, expect: Option<&'static str>) -> Case {
    let mut body = String::new();
    for (index, op) in ops.split(' ').enumerate() {
        writeln!(body, " {}", must_stmt(op, index)).expect("write to String");
    }
    let source = format!("{MUST_PRELUDE}function subject() returns Int effects [ffi] do\n{body} return 0\nend\n");
    Case(format!("must {ops}"), source, expect)
}

/// A well-formed interleaving of 1–3 obligations, then (half the time) one fault injection.
fn random_must_trace(rng: &mut Rng) -> Vec<String> {
    let ids: Vec<String> = (0..=rng.range(3)).map(|n| format!("t{n}")).collect();
    // Per id, pending ops in reverse: `create`, then `consume` or `take`.
    let mut pending = Vec::new();
    for id in &ids {
        let finish = if rng.next_bool() { "consume" } else { "take" };
        pending.push(vec![format!("{finish}:{id}"), format!("create:{id}")]);
    }
    let mut trace = Vec::new();
    while pending.iter().any(|ops| !ops.is_empty()) {
        let mut live: Vec<_> = pending.iter_mut().filter(|ops| !ops.is_empty()).collect();
        let pick = rng.range(live.len());
        trace.extend(live[pick].pop());
    }
    let id = ids[rng.range(ids.len())].clone();
    let at = rng.range(trace.len() + 1);
    match rng.range(12) {
        0 => trace.insert(at, format!("use:{id}")),
        1 => trace.insert(at, format!("consume:{id}")),
        2 => trace.insert(at, format!("take:{id}")),
        3 => trace.insert(at, "drop_rval".to_owned()),
        4 => trace.insert(at, "use:ghost".to_owned()),
        5 => {
            let finish = trace.iter().rposition(|op| op.ends_with(&format!(":{id}")));
            if let Some(finish) = finish.filter(|_| trace.len() > 1) {
                trace.remove(finish);
            }
        }
        _ => {}
    }
    trace
}

#[rustfmt::skip]
const MUST_TARGETED: [(&str, &str); 12] = [
    ("create:t consume:t", "1"),
    ("create:t take:t", "1"),
    ("create:a create:b consume:b take:a", "1"),
    ("create:t", "unconsumedMust"),
    ("drop_rval", "unconsumedMust"),
    ("create:t consume:t consume:t", "doubleConsume"),
    ("create:t take:t consume:t", "useAfterMove"),
    ("create:t use:t consume:t", "linearCopy"),
    ("create:t consume:t use:t", "doubleConsume"),
    ("consume:t", "unknownId"),
    ("create:a create:b consume:a", "unconsumedMust"),
    ("create:a consume:a drop_rval", "unconsumedMust"),
];

#[test]
fn must_obligations_match_lean() {
    let mut cases = MUST_TARGETED
        .iter()
        .map(|(ops, expect)| must_case(ops, Some(expect)))
        .collect::<Vec<_>>();
    // `let u = handoff(take t)` moves `t` into a fresh obligation `u`: touching `t` afterwards
    // is a use-after-move, while finishing only `u` is accepted. Each trace mirrors its body.
    let moved = "take:t create:u consume:t consume:u";
    for (tail, query, expect) in [
        (" consume(take t)\n", moved, "useAfterMove"),
        ("", "take:t create:u consume:u", "1"),
    ] {
        let source = format!(
            "{MUST_PRELUDE}extern function handoff(take t: Ticket) returns Ticket effects [ffi]\nfunction subject() returns Int effects [ffi] do\n let t = openTx()\n let u = handoff(take t)\n{tail} consume(take u)\n return 0\nend\n"
        );
        cases.push(Case(format!("must create:t {query}"), source, Some(expect)));
    }
    let mut rng = Rng::new(0x5a1_0b11);
    cases.extend((0..80).map(|_| must_case(&random_must_trace(&mut rng).join(" "), None)));
    differential("must", MUST_FAULTS, &cases, 50);
}

// ---------------------------------------------------------------- `Secret<T>` flow

const EFFECTS: [&str; 6] = ["alloc", "io", "net", "log", "ffi", "hw"];

const SECRET_SINKS: &str = "log io net ffi hw alloc pure return_secret return_plain branch eq";

#[rustfmt::skip]
fn secret_source(sink: &str, ty: &str) -> String {
    match sink {
        "return_secret" => format!("function subject(k: {ty}) returns {ty} do\n return k\nend\n"),
        "return_plain" => format!("function subject(k: {ty}) returns Int do\n return k\nend\n"),
        // Branch on a `Secret<Bool>` itself, so no `==` on the secret rejects first.
        "branch" => format!("function subject(flag: {}) returns Int do\n if flag\n  return 1\n end\n return 0\nend\n", ty.replace("Int", "Bool")),
        "eq" => format!("function subject(k: {ty}, j: {ty}) returns Bool do\n return k == j\nend\n"),
        "pure" => format!("function sink(x: {ty}) returns Unit do\n return\nend\nfunction subject(k: {ty}) returns Unit do\n sink(k)\n return\nend\n"),
        effect => format!("function sink(x: {ty}) returns Unit effects [{effect}] do\n return\nend\nfunction subject(k: {ty}) returns Unit effects [{effect}] do\n sink(k)\n return\nend\n"),
    }
}

#[test]
fn secret_flow_matches_lean() {
    let mut cases = Vec::new();
    for sink in SECRET_SINKS.split(' ') {
        for (taint, ty) in [("0", "Int"), ("1", "Secret<Int>")] {
            let leaks = !matches!(sink, "alloc" | "pure" | "return_secret");
            let expect = ["1", "secretLeak"][usize::from(taint == "1" && leaks)];
            let query = format!("secret {taint} {sink}");
            cases.push(Case(query, secret_source(sink, ty), Some(expect)));
        }
    }
    differential("secret", "secretLeak", &cases, 22);
}

// ---------------------------------------------------------------- effect budgets

fn effect_set(mask: usize) -> Vec<&'static str> {
    EFFECTS
        .iter()
        .enumerate()
        .filter(|(bit, _)| mask & (1 << bit) != 0)
        .map(|(_, e)| *e)
        .collect()
}

fn effect_case(budget: &[&str], callee: &[&str]) -> Case {
    let csv = |set: &[&str]| match set {
        [] => "none".to_owned(),
        _ => set.join(","),
    };
    let clause = |set: &[&str]| format!(" effects [{}]", set.join(", ")).replace(" effects []", "");
    let source = format!(
        "function callee(x: Int) returns Unit{} do\n return\nend\nfunction subject(x: Int) returns Unit{} do\n callee(x)\n return\nend\n",
        clause(callee),
        clause(budget)
    );
    let allowed = callee.iter().all(|effect| budget.contains(effect));
    let expect = if allowed { "1" } else { "effectViolation" };
    let query = format!("effect {} {}", csv(budget), csv(callee));
    Case(query, source, Some(expect))
}

#[test]
fn effect_budgets_match_lean() {
    // Exhaustive: every (caller budget, callee) pair of effect subsets, `none` included.
    let mut cases = Vec::new();
    for budget in 0..64 {
        for callee in 0..64 {
            cases.push(effect_case(&effect_set(budget), &effect_set(callee)));
        }
    }
    // Seeded-random: shuffled effect order must not change either verdict.
    let mut rng = Rng::new(0x5a1_eff3);
    for _ in 0..64 {
        let mut budget = effect_set(rng.range(64));
        let mut callee = effect_set(rng.range(64));
        for set in [&mut budget, &mut callee] {
            for index in (1..set.len()).rev() {
                set.swap(index, rng.range(index + 1));
            }
        }
        cases.push(effect_case(&budget, &callee));
    }
    differential("effect", "effectViolation", &cases, 64 * 64 + 64);
}

// ---------------------------------------------------------------- `CryptoPolicy`

const KEMS: [&str; 3] = ["ML-KEM-768", "X25519MLKEM768", "X25519"];

const SIGS: [&str; 3] = ["ML-DSA-65", "SLH-DSA", "Ed25519"];

fn post_quantum(suite: &str) -> bool {
    suite
        .split_once(':')
        .is_some_and(|(kex, sig)| kex != "X25519" && sig != "Ed25519")
}

/// Reference `negotiate`: the first post-quantum offer, else (`hybrid` only) the first offer.
fn negotiate(policy: &str, offers: &[String]) -> Option<String> {
    let pq = offers.iter().find(|offer| post_quantum(offer));
    pq.or_else(|| offers.first().filter(|_| policy == "hybrid"))
        .cloned()
}

fn verdict(selected: Option<String>) -> LeanOracleResult {
    let downgrade = || LeanOracleResult::Fault("downgradeRejected".to_owned());
    selected.map_or_else(downgrade, LeanOracleResult::Value)
}

#[test]
fn crypto_policy_matches_lean() {
    let Some(oracle) = oracle() else { return };
    let suites = KEMS
        .iter()
        .flat_map(|kex| SIGS.iter().map(move |sig| format!("{kex}:{sig}")))
        .collect::<Vec<_>>();
    let (mut queries, mut expected) = (Vec::new(), Vec::new());
    for policy in ["strict", "hybrid"] {
        for suite in &suites {
            let lone = negotiate(policy, std::slice::from_ref(suite));
            queries.push(format!("policy {policy} {}", suite.replace(':', " ")));
            expected.push(verdict(lone.clone().map(|_| "1".to_owned())));
            queries.push(format!("policy_list {policy} {suite}"));
            expected.push(verdict(lone));
        }
    }
    // Adversarial classical-first orders (indices into `suites`), then seeded-random lists.
    let mut rng = Rng::new(0x5a1_c4b7);
    let mut lists = vec![vec![8, 0], vec![6, 2, 4], vec![8, 7, 6], vec![7, 5, 3, 1]];
    lists.extend((0..120).map(|_| (0..=rng.range(4)).map(|_| rng.range(9)).collect()));
    for list in &lists {
        let offers: Vec<String> = list.iter().map(|&index| suites[index].clone()).collect();
        for policy in ["strict", "hybrid"] {
            for order in [offers.clone(), offers.iter().rev().cloned().collect()] {
                queries.push(format!("policy_list {policy} {}", order.join(" ")));
                expected.push(verdict(negotiate(policy, &order)));
            }
        }
    }
    // Malformed queries (no offers, an unknown policy) are `invalidQuery`, never a verdict.
    queries.extend(["policy_list strict", "policy compat X25519 Ed25519"].map(str::to_owned));
    expected.resize(
        queries.len(),
        LeanOracleResult::Fault("invalidQuery".to_owned()),
    );
    let verdicts = oracle.run_batch(&queries).expect("Lean policy batch");
    for ((query, got), want) in queries.iter().zip(&verdicts).zip(&expected) {
        assert_eq!(got, want, "{query}");
        let LeanOracleResult::Value(selected) = got else {
            continue;
        };
        let offers = query.split(' ').skip(2).collect::<Vec<_>>();
        if let Some(policy) = query.strip_prefix("policy_list ") {
            // Strict never downgrades; any policy picks a PQ offer whenever one is offered.
            let pq_required =
                policy.starts_with("strict") || offers.iter().any(|o| post_quantum(o));
            assert!(offers.contains(&selected.as_str()), "{query}: {selected}");
            let downgraded = pq_required && !post_quantum(selected);
            assert!(!downgraded, "{query}: downgraded to {selected}");
        }
    }
    let count = queries.len();
    eprintln!("policy: {count} policy/policy_list queries, 0 divergences");
}
