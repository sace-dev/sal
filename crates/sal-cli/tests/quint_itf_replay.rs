//! Wave 5B: `sal test --replay <trace.itf.json>` replays Quint `--mbt` ITF traces through the
//! JIT-compiled SAL vault state machine `VAULT`, mirrored one-to-one by
//! `models/sal_itf_vault.qnt`. The `tests/fixtures/itf/` traces are Quint 0.35 output (only
//! `#meta.description` / `timestamp` dropped), regenerated live by
//! `live_quint_counterexamples_replay` when `quint` is installed:
//!
//! ```text
//! vault_valid:          quint run sal_itf_vault.qnt --mbt --invariant=InvAll --max-samples=1 --max-steps=8 --seed=0x5c5 --n-threads=1
//! vault_int32_overflow: quint run sal_itf_vault.qnt --mbt --invariant=InvTotalFitsInt32 --max-samples=500 --max-steps=4 --seed=0x5b1 --n-threads=1
//! vault_overdraft:      quint run sal_itf_vault_overdraft_bug.qnt --mbt --invariant=InvAll --max-samples=500 --max-steps=5 --seed=0x5b5 --n-threads=1
//! ```

#![forbid(unsafe_code)]

mod common;

use common::{TempDir, output_text, sal};
use serde_json::{Value, json};
use std::path::{Path, PathBuf};
use std::process::Command;

const VAULT: &str = r#"choice Phase
  Open
  Locked(by: Int)
  Closed
end

record Vault
  total: Int
  deposits: Int
  phase: Phase
  slots: Array<Int, 3>
  sealed: Bool
  owner: String
end

function init() returns Vault do
  return Vault(total: 0, deposits: 0, phase: Open, slots: [0, 0, 0], sealed: false, owner: "escrow")
end

function deposit(s: Vault, slot: Int, amount: Int) returns Vault
  requires slot >= 0 and slot < 3
  requires amount > 0
do
  var v = s
  v.total = v.total + amount
  v.deposits = v.deposits + 1
  arraySet(edit v.slots, slot, arrayGet(v.slots, slot) + amount)
  return v
end

function withdraw(s: Vault, slot: Int, amount: Int) returns Vault
  requires slot >= 0 and slot < 3
  requires amount >= 1
do
  var v = s
  let held = arrayGet(v.slots, slot)
  if amount <= held
    v.total = v.total - amount
    arraySet(edit v.slots, slot, held - amount)
  end
  return v
end

function lock(edit s: Vault, who: Int)
  requires who >= 0
do
  s.phase = Locked(by: who)
  s.sealed = true
end

function invTotalMatchesSlots(s: Vault) returns Bool do
  return s.total == arrayGet(s.slots, 0) + arrayGet(s.slots, 1) + arrayGet(s.slots, 2)
end

function invSlotsNonNegative(s: Vault) returns Bool do
  return arrayGet(s.slots, 0) >= 0 and arrayGet(s.slots, 1) >= 0 and arrayGet(s.slots, 2) >= 0
end
"#;

/// The planted width bug: `total` stored in an `Int32` (Quint's `InvTotalFitsInt32`).
const INT32_BUG: [(&str, &str); 4] = [
    ("total: Int\n", "total: Int32\n"),
    ("v.total = v.total + amount", "v.total = v.total + (amount as Int32)"),
    ("v.total = v.total - amount", "v.total = v.total - (amount as Int32)"),
    ("return s.total == ", "return s.total as Int == "),
];

/// The planted overdraft bug of `sal_itf_vault_overdraft_bug.qnt`: no balance check.
const OVERDRAFT_BUG: [(&str, &str); 1] = [("if amount <= held", "if amount > 0")];

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/itf").join(name)
}

/// `VAULT` with every `(from, to)` edit applied (each must apply).
fn plant(edits: &[(&str, &str)]) -> String {
    edits.iter().fold(VAULT.to_string(), |src, (from, to)| {
        assert!(src.contains(from), "edit `{from}` does not apply");
        src.replace(from, to)
    })
}

/// Runs `sal test --replay <trace> vault.sal`: `(success, stdout + stderr)`.
fn replay(src: &str, trace: &Path) -> (bool, String) {
    let dir = TempDir::new("itf_replay");
    let sal_file = dir.write("vault.sal", src);
    let out = sal(dir.path(), &["test", "--replay", &trace.to_string_lossy(), &sal_file.to_string_lossy()]);
    let text = output_text(&out);
    eprintln!("{text}");
    (out.status.success(), text)
}

/// Replays a JSON trace written to a temp file.
fn replay_json(src: &str, trace: &str) -> (bool, String) {
    let dir = TempDir::new("itf_trace");
    let path = dir.write("t.itf.json", trace);
    replay(src, &path)
}

fn assert_lines(text: &str, lines: &[&str]) {
    for line in lines {
        assert!(text.lines().any(|l| l == *line), "missing line `{line}` in:\n{text}");
    }
}

fn valid_trace() -> Value {
    let text = std::fs::read_to_string(fixture("vault_valid.itf.json")).expect("valid fixture");
    serde_json::from_str(&text).expect("valid fixture JSON")
}

#[test]
fn valid_trace_replays_against_fixed_vault() {
    let (ok, text) = replay(VAULT, &fixture("vault_valid.itf.json"));
    assert!(ok, "{text}");
    assert_lines(&text, &[
        "PASS state 0  init()",
        "PASS state 2  withdraw(slot = 0, amount = 1500000000)",
        "PASS state 6  withdraw(slot = 2, amount = 9)",
        "PASS state 7  lock(who = 7)",
        "replay: 8 passed, 0 failed (2 invariant check(s) per state)",
    ]);
    assert!(text.contains("(state `Vault`, invariants: invTotalMatchesSlots, invSlotsNonNegative)"), "{text}");
}

#[test]
fn int32_counterexample_traps_buggy_vault_and_passes_fixed_vault() {
    let trace = fixture("vault_int32_overflow.itf.json");
    let (ok, text) = replay(&plant(&INT32_BUG), &trace);
    assert!(!ok, "the Int32 vault must not survive Quint's counterexample:\n{text}");
    assert_lines(&text, &["PASS state 2  deposit(slot = 0, amount = 9)", "replay: 3 passed, 1 failed (state 3, action `deposit`)"]);
    let head = "FAIL state 3  deposit(slot = 0, amount = 1500000000): `deposit` trapped: overflow at ";
    assert_trap_line(&text, head, "vault.sal:25:4 in `deposit` (`v.total + (amount as Int32)`)");
    let (ok, text) = replay(VAULT, &trace);
    assert!(ok, "{text}");
    assert_lines(&text, &["PASS state 3  deposit(slot = 0, amount = 1500000000)", "replay: 4 passed, 0 failed (2 invariant check(s) per state)"]);
}

#[test]
fn overdraft_counterexample_diverges_from_fixed_vault_and_breaks_buggy_invariant() {
    let trace = fixture("vault_overdraft.itf.json");
    let (ok, text) = replay(VAULT, &trace);
    assert!(!ok, "{text}");
    assert_lines(&text, &[
        "PASS state 1  deposit(slot = 2, amount = 4)",
        "FAIL state 2  withdraw(slot = 0, amount = 9): the SAL state diverges from the trace",
        "    slots[0]: expected -9, actual 0",
        "    total: expected -5, actual 4",
        "replay: 2 passed, 1 failed (state 2, action `withdraw`)",
    ]);
    let (ok, text) = replay(&plant(&OVERDRAFT_BUG), &trace);
    assert!(!ok, "{text}");
    assert_lines(&text, &["FAIL state 2  withdraw(slot = 0, amount = 9): invariant `invSlotsNonNegative` is violated"]);
}

#[test]
fn contract_violations_and_field_divergences_report_the_exact_state() {
    let valid = fixture("vault_valid.itf.json");
    let (ok, text) = replay(&plant(&[("requires amount >= 1", "requires amount >= 1 and amount < 1000")]), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["replay: 2 passed, 1 failed, 5 not replayed (state 2, action `withdraw`)"]);
    let head = "FAIL state 2  withdraw(slot = 0, amount = 1500000000): `withdraw` trapped: contract violated at ";
    assert_trap_line(&text, head, "vault.sal:33:3 in `withdraw` (`requires amount >= 1 and amount < 1000`)");
    let inv = "function invScaled(s: Vault) returns Bool do\n  return s.total * 2000000000000000000 >= 0\nend\n";
    let (ok, text) = replay(&format!("{VAULT}{inv}"), &valid);
    assert!(!ok, "{text}");
    let line = VAULT.lines().count() + 2;
    assert!(text.lines().any(|l| l.starts_with("FAIL state 3  deposit(slot = 2, amount = 5): invariant `invScaled` trapped: overflow at ") && l.ends_with(&format!("/vault.sal:{line}:3 in `invScaled` (`s.total * 2000000000000000000`)"))), "{text}");
    let (ok, text) = replay(&plant(&[("Locked(by: who)", "Locked(by: who + 1)"), ("s.sealed = true", "s.sealed = false")]), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["FAIL state 7  lock(who = 7): the SAL state diverges from the trace", "    phase.Locked.by: expected 7, actual 8", "    sealed: expected true, actual false"]);
    let (ok, text) = replay(&plant(&[("Locked(by: who)", "Closed")]), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["    phase: expected Locked, actual Closed"]);
    assert!(!text.contains("phase.Locked.by"), "a payload under a mismatched tag is not compared:\n{text}");
    let (ok, text) = replay(&plant(&[("owner: \"escrow\"", "owner: \"bank\"")]), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["FAIL state 0  init(): the SAL state diverges from the trace", "    owner: expected \"escrow\", actual a different value"]);
}

#[test]
fn malformed_traces_fail_closed() {
    let mut cases: Vec<(String, &str)> = vec![
        ("not json".into(), "not valid JSON"),
        ("[]".into(), "the top level must be a JSON object"),
        (r#"{"vars": ["total"]}"#.into(), "missing `states` array"),
        (r#"{"vars": ["total"], "states": []}"#.into(), "`states` must hold 1 to"),
        (r#"{"vars": [], "states": [{}]}"#.into(), "the trace has no state variables"),
    ];
    let mutate = |f: &dyn Fn(&mut Value)| {
        let mut trace = valid_trace();
        f(&mut trace);
        trace.to_string()
    };
    let state = |i: usize, f: &dyn Fn(&mut serde_json::Map<String, Value>)| mutate(&|t| f(t["states"][i].as_object_mut().expect("state")));
    cases.push((state(1, &|s| { s.remove("total"); }), "state 1 is missing variable `total`"));
    cases.push((state(2, &|s| { s.insert("bonus".into(), json!(1)); }), "state 2 has variable `bonus`, which `vars` does not list"));
    cases.push((state(3, &|s| { s.insert("total".into(), json!({"#bigint": "12x"})); }), "invalid `#bigint` `12x`"));
    cases.push((state(3, &|s| { s.insert("total".into(), json!(1.5)); }), "non-integer number `1.5`"));
    cases.push((state(3, &|s| { s.insert("sealed".into(), Value::Null); }), "`null` is not an ITF value"));
    cases.push((state(3, &|s| { s.insert("slots".into(), json!({"#list": []})); }), "unknown ITF encoding `#list`"));
    cases.push((state(0, &|s| { s.insert("mbt::actionTaken".into(), json!(7)); }), "`mbt::actionTaken` must be a string"));
    let with_bonus = mutate(&|t| {
        t["vars"].as_array_mut().expect("vars").push(json!("bonus"));
        for s in t["states"].as_array_mut().expect("states") {
            s["bonus"] = json!({"#bigint": "0"});
        }
    });
    cases.push((with_bonus, "trace variable `bonus` is not a field of state record `Vault` (fields: total, deposits, phase, slots, sealed, owner)"));
    for (trace, want) in &cases {
        let (ok, text) = replay_json(VAULT, trace);
        assert!(!ok && text.contains(want), "want `{want}`:\n{text}");
        assert!(!text.contains("PASS state"), "a malformed trace must not replay:\n{text}");
    }
    let (ok, text) = replay(VAULT, Path::new("/nonexistent/trace.itf.json"));
    assert!(!ok && text.contains("cannot read ITF trace `/nonexistent/trace.itf.json`"), "{text}");
    let paused = state(4, &|s| { s.insert("phase".into(), json!({"tag": "Paused", "value": {"#tup": []}})); });
    let (ok, text) = replay_json(VAULT, &paused);
    assert!(!ok, "{text}");
    assert_lines(&text, &["    phase: the trace has Paused, which the SAL state cannot hold: unknown variant `Paused`"]);
}

#[test]
fn missing_state_or_transition_functions_fail_closed() {
    let valid = fixture("vault_valid.itf.json");
    let (ok, text) = replay(&plant(&[("function lock(", "function lockVault(")]), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["PASS state 6  withdraw(slot = 2, amount = 9)", "FAIL state 7  lock: cannot replay action `lock`: no SAL function `lock` implements trace action `lock`"]);
    let (ok, text) = replay(&plant(&[("function init(", "function start(")]), &valid);
    assert!(!ok && text.contains("no SAL function `init` builds the trace's initial state (state 0)"), "{text}");
    let (ok, text) = replay(&plant(&[("who: Int)", "who: Int, reason: Int)")]), &valid);
    assert!(!ok && text.contains("action `lock` parameter `reason` has no `mbt::nondetPicks` value"), "{text}");
    let (ok, text) = replay(&plant(&[("function withdraw(s: Vault, slot: Int", "function withdraw(slot: Int, s: Vault")]), &valid);
    assert!(!ok && text.contains("action `withdraw` must take the state `Vault` as its first parameter, not `Int`"), "{text}");
    let reserved = format!("{VAULT}\nfunction itfReplayA0() returns Int do\n  return 0\nend\n");
    let (ok, text) = replay(&reserved, &valid);
    assert!(!ok && text.contains("uses the reserved replay prefix `itfReplay`"), "{text}");
}

/// A one-field state whose `init` has a contract and the only leaf is a static divergence.
const NOTE: &str = "record Note\n  text: String\nend\n\nfunction init(n: Int) returns Note\n  requires n > 0\ndo\n  return Note(text: \"x\")\nend\n";

/// A one-state `NOTE` trace with pick `n` and `text`.
fn note_trace(n: i64, text: &str) -> String {
    json!({"vars": ["text"], "states": [{"mbt::nondetPicks": {"n": {"tag": "Some", "value": {"#bigint": n.to_string()}}}, "text": text}]}).to_string()
}

#[test]
fn unreplayed_fields_and_non_unit_nullary_payloads_fail_closed() {
    let mut no_owner = valid_trace();
    no_owner["vars"] = json!(["total", "deposits", "phase", "slots", "sealed"]);
    for s in no_owner["states"].as_array_mut().expect("states") {
        s.as_object_mut().expect("state").remove("owner");
    }
    let (ok, text) = replay_json(VAULT, &no_owner.to_string());
    assert!(!ok && text.contains("field `owner` of state record `Vault` is missing from the trace variables"), "{text}");
    assert!(!text.contains("PASS state"), "{text}");
    let mut open5 = valid_trace();
    open5["states"][0]["phase"] = json!({"tag": "Open", "value": {"#bigint": "5"}});
    let (ok, text) = replay_json(VAULT, &open5.to_string());
    assert!(!ok, "{text}");
    assert_lines(&text, &["    phase.Open: the trace has 5, which the SAL state cannot hold: a variant without fields takes the unit payload, the trace has 5"]);
}

#[test]
fn transition_traps_are_reported_without_leaf_probes_or_invariants() {
    let (ok, text) = replay_json(NOTE, &note_trace(0, "a\u{2028}b"));
    assert!(!ok, "{text}");
    assert_trap_line(&text, "FAIL state 0  init(n = 0): `init` trapped: contract violated at ", "vault.sal:6:3 in `init` (`requires n > 0`)");
    for sep in ['\u{2028}', '\u{2029}'] {
        let (ok, text) = replay_json(NOTE, &note_trace(1, &format!("a{sep}b")));
        assert!(!ok && text.contains(&format!("holds U+{:04X}, which a SAL string literal cannot spell", u32::from(sep))), "{text}");
        assert!(!text.contains("internal error"), "{text}");
    }
    assert!(replay_json(NOTE, &note_trace(1, "x")).0, "the valid one-state trace must pass");
}

#[test]
fn namespaced_state_machines_replay() {
    let ns = |src: &str| format!("namespace Bank\n{src}end\n");
    let valid = fixture("vault_valid.itf.json");
    let (ok, text) = replay(&ns(VAULT), &valid);
    assert!(ok, "{text}");
    assert!(text.contains("(state `Bank::Vault`, invariants: Bank::invTotalMatchesSlots, Bank::invSlotsNonNegative)"), "{text}");
    assert_lines(&text, &["PASS state 7  lock(who = 7)", "replay: 8 passed, 0 failed (2 invariant check(s) per state)"]);
    let (ok, text) = replay(&ns(&plant(&[("Locked(by: who)", "Locked(by: who + 1)")])), &valid);
    assert!(!ok, "{text}");
    assert_lines(&text, &["FAIL state 7  lock(who = 7): the SAL state diverges from the trace", "    phase.Locked.by: expected 7, actual 8"]);
}

/// Quint's own counterexamples, regenerated live, replay to the same verdicts.
#[test]
fn live_quint_counterexamples_replay() {
    if !Command::new("quint").arg("--version").output().is_ok_and(|o| o.status.success()) {
        eprintln!("SKIP: `quint` missing");
        return;
    }
    let models = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../models");
    let dir = TempDir::new("itf_live");
    let run = |model: &str, invariant: &str, seed: &str| {
        let out_itf = dir.path().join(format!("{model}.{invariant}.itf.json"));
        let mut cmd = Command::new("quint");
        cmd.current_dir(&models).args(["run", model, "--mbt", "--max-samples=500", "--max-steps=6", "--n-threads=1"]);
        cmd.arg(format!("--invariant={invariant}")).arg(format!("--seed={seed}")).arg(format!("--out-itf={}", out_itf.display()));
        let out = cmd.output().expect("run quint");
        assert!(!out.status.success(), "{model}: Quint found no `{invariant}` counterexample");
        out_itf
    };
    let overflow = run("sal_itf_vault.qnt", "InvTotalFitsInt32", "0x5b1");
    let (ok, text) = replay(&plant(&INT32_BUG), &overflow);
    assert!(!ok && text.contains("trapped: overflow"), "{text}");
    assert!(replay(VAULT, &overflow).0, "the fixed vault must replay the overflow counterexample");
    let overdraft = run("sal_itf_vault_overdraft_bug.qnt", "InvAll", "0x5b5");
    let (ok, text) = replay(VAULT, &overdraft);
    assert!(!ok && text.contains("the SAL state diverges from the trace"), "{text}");
    let (ok, text) = replay(&plant(&OVERDRAFT_BUG), &overdraft);
    assert!(!ok && text.contains("invariant `invSlotsNonNegative` is violated"), "{text}");
}

/// Asserts a line `<head><temp dir>/<tail>`: a located trap names the replayed `.sal` file.
fn assert_trap_line(text: &str, head: &str, tail: &str) {
    assert!(text.lines().any(|l| l.starts_with(head) && l.ends_with(&format!("/{tail}"))), "missing line `{head}…/{tail}` in:\n{text}");
}

#[test]
fn invariant_prefix_discovery_accepts_inv_and_invariant_only() {
    let extra = concat!(
        "\nfunction invariantAll(s: Vault) returns Bool do\n  return s.total >= 0\nend\n",
        "function invert(s: Vault) returns Bool do\n  return false\nend\n",
        "function invalid(s: Vault) returns Bool do\n  return false\nend\n",
        "function invariants(s: Vault) returns Bool do\n  return false\nend\n",
    );
    let src = format!("{VAULT}{extra}");
    let (ok, text) = replay(&src, &fixture("vault_valid.itf.json"));
    assert!(ok, "{text}");
    assert!(text.contains("invariants: invTotalMatchesSlots, invSlotsNonNegative, invariantAll)"), "{text}");
    assert_lines(&text, &["replay: 8 passed, 0 failed (3 invariant check(s) per state)"]);
    let violated = src.replace("return s.total >= 0", "return s.total < 0");
    let (ok, text) = replay(&violated, &fixture("vault_valid.itf.json"));
    assert!(!ok, "{text}");
    assert!(text.contains("invariant `invariantAll` is violated"), "{text}");
}
