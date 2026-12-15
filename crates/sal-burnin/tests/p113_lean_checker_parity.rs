//! Phase 1.1.3 (Neon Wave 1 P1-9): live differential parity between `sal_core::parse_module`
//! with `sal_core::check_module` and the executable Lean 4 oracle (`sal-lean-oracle`) for closure
//! captures (`ClosuresModel`), the linear `must` ledger, and higher-order `may_suspend` effect
//! polymorphism (`SuspendPoly`). Every case is a real SAL program plus the Lean query that
//! models it, and the two accept/reject verdicts are compared directly: no Rust mirror of
//! either decision procedure sits in between. When both reject, `sal-core` must also name the
//! fault Lean names, so an unrelated checker error never passes for an agreeing rejection.
//!
//! Bridging rules: a `must` is discharged iff its `must_ledger` ends consumed (`OK:4`), and a
//! SAL effect set's `SuspendPoly` signature adds `suspend` exactly when it has `io` or `net`.

#![cfg(unix)]
#![forbid(unsafe_code)]
#![warn(clippy::pedantic)]

use sal_burnin::lean_oracle::p113::{CaptureCase, CaptureMode, well_signed_query};
use sal_burnin::lean_oracle::{LeanBatchOracle, LeanOracleResult};
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::time::Duration;

/// A Lean query and the SAL program it models.
struct Case {
    query: String,
    source: String,
    /// For a combination the program cannot isolate (its setup, or the same use outside any
    /// closure, is itself illegal), the diagnostic a rejection must carry instead of the Lean
    /// fault's.
    unreachable: Option<&'static str>,
}

impl Case {
    fn new(query: String, source: String) -> Self {
        Self { query, source, unreachable: None }
    }
}

/// How one suite reads the Lean reply and which `sal-core` diagnostics back each verdict.
struct Suite {
    name: &'static str,
    faults: &'static [&'static str],
    accepts: fn(&str) -> bool,
    /// Per Lean rejection, the `sal-core` fragments one of which a rejection must carry.
    evidence: fn(&LeanOracleResult) -> &'static [&'static str],
    /// Every `sal-core` diagnostic must contain one of these; anything else is a synthesis bug.
    categories: &'static [&'static str],
}

/// The Lean oracle. On Linux it is Lake-built on first use and must exist; elsewhere a missing
/// executable skips the suite.
fn oracle() -> Option<LeanBatchOracle> {
    match LeanBatchOracle::discover_or_build() {
        Ok(oracle) => Some(oracle.with_timeout(Duration::from_mins(2))),
        Err(error) => {
            let linux = cfg!(target_os = "linux");
            assert!(!linux, "`lake build sal-lean-oracle` failed in proofs/: {error}");
            eprintln!("SKIP: sal-lean-oracle missing (run `lake build sal-lean-oracle` in proofs/)");
            None
        }
    }
}

/// `sal-core`'s verdict on a generated program: `Ok`, or its diagnostics, one per line.
fn core_verdict(source: &str) -> Result<(), String> {
    let module = parse_module(source)
        .unwrap_or_else(|error| panic!("generated SAL must parse: {error:?}\n{source}"));
    check_module(&module).map_err(|error| {
        let messages = error.diagnostics.iter().map(|d| d.message.as_str());
        messages.collect::<Vec<_>>().join("\n")
    })
}

/// Check every program with `sal-core`, ask Lean every query in one batch, and assert that
/// `check_module(program).is_ok()` equals Lean's acceptance for every case, and that each
/// agreeing rejection carries the fault Lean names.
fn differential(suite: &Suite, cases: &[Case]) {
    let core = cases.iter().map(|c| core_verdict(&c.source)).collect::<Vec<_>>();
    let accepted = core.iter().filter(|v| v.is_ok()).count();
    let name = suite.name;
    assert!(accepted > 0 && accepted < cases.len(), "{name}: degenerate {accepted}/{}", cases.len());
    let in_category = |d: &str| suite.categories.iter().any(|needle| d.contains(needle));
    for (case, core) in cases.iter().zip(&core) {
        let off = core.as_ref().err().filter(|d| !d.lines().all(in_category));
        assert!(off.is_none(), "{name}: off-category {off:?}\n{}", case.source);
    }
    let Some(oracle) = oracle() else { return };
    let queries = cases.iter().map(|c| c.query.as_str()).collect::<Vec<_>>();
    let replies = oracle.run_batch(&queries).expect("Lean oracle batch");
    let mut divergences = Vec::new();
    for ((case, reply), core) in cases.iter().zip(&replies).zip(&core) {
        let lean = match reply {
            LeanOracleResult::Value(value) => (suite.accepts)(value),
            LeanOracleResult::Fault(kind) if suite.faults.contains(&kind.as_str()) => false,
            LeanOracleResult::Fault(kind) => panic!("{name}: unexpected Lean fault {kind} for `{}`", case.query),
        };
        let evidence = case.unreachable.as_ref().map_or_else(|| (suite.evidence)(reply), std::slice::from_ref);
        let misattributed = core.as_ref().is_err_and(|d| !evidence.iter().any(|needle| d.contains(needle)));
        if lean != core.is_ok() || (!lean && misattributed) {
            let why = if lean == core.is_ok() { "rejected for another reason" } else { "verdicts differ" };
            divergences.push(format!("`{}` ({why}): lean={reply:?} check_module={core:?}\n{}", case.query, case.source));
        }
    }
    assert!(
        divergences.is_empty(),
        "{name}: {} of {} cases diverge between check_module and Lean:\n{}",
        divergences.len(),
        cases.len(),
        divergences.join("\n")
    );
    let unreachable = cases.iter().filter(|c| c.unreachable.is_some()).count();
    eprintln!(
        "{name}: {} live check_module <-> Lean cases ({accepted} accepted, {unreachable} not isolable), 0 divergences",
        cases.len()
    );
}

// ---------------------------------------------------------------- closure captures

const CAPTURE_PRELUDE: &str = "record Cell\n v: Int\nend\nmust record Token\n v: Int\nend\nfunction peekCell(c: Cell) returns Unit do\n return\nend\nfunction touchCell(edit c: Cell) returns Unit do\n c.v = c.v + 1\n return\nend\nfunction dropCell(take c: Cell) returns Unit do\n return\nend\nfunction peekToken(t: Token) returns Unit do\n return\nend\nfunction touchToken(edit t: Token) returns Unit do\n t.v = t.v + 1\n return\nend\nfunction consume(take t: Token) returns Unit do\n consume(take t)\n return\nend\n";

/// `sal-core`'s refusal of a `read` / `edit` use of the `must` `x`.
const MUST_USE: &str = "cannot copy or read linear `must` value `x: Token`";

/// A closure that uses `x` (a `Token` if `must`, else a `Cell`) in exactly `mode`.
fn capturing_closure(mode: CaptureMode, must: bool) -> String {
    let ty = if must { "Token" } else { "Cell" };
    let use_x = match mode {
        CaptureMode::Read => format!("peek{ty}(x)"),
        CaptureMode::Edit => format!("touch{ty}(edit x)"),
        CaptureMode::Take if must => "consume(take x)".to_owned(),
        CaptureMode::Take => "dropCell(take x)".to_owned(),
    };
    format!("function() returns Unit do\n  {use_x}\n end")
}

/// The SAL program for one `capture` query: closure `c` captures `x` in `mode`; with
/// `aliased_edit`, closure `f` already holds an `edit` capture of `x` and runs after `c` is
/// built; an escaping `c` is returned, otherwise it is invoked once. A `must` `x` that `c`
/// does not move is consumed afterwards, so an unconsumed `must` never causes a rejection.
fn capture_case(case: CaptureCase) -> Case {
    let ty = if case.must { "Token" } else { "Cell" };
    let binding = if case.mutable { "let mut" } else { "let" };
    let mut body = format!(" {binding} x = {ty}(v: 1)\n");
    if case.aliased_edit {
        writeln!(body, " let f = {}", capturing_closure(CaptureMode::Edit, case.must)).expect("write to String");
    }
    writeln!(body, " let c = {}", capturing_closure(case.mode, case.must)).expect("write to String");
    if case.aliased_edit {
        body.push_str(" f()\n");
    }
    let settle = if case.must && case.mode != CaptureMode::Take { " consume(take x)\n" } else { "" };
    let ret = if case.escapes {
        body.push_str(settle);
        body.push_str(" return c\n");
        "FnOnce() returns Unit"
    } else {
        body.push_str(" c()\n");
        body.push_str(settle);
        body.push_str(" return\n");
        "Unit"
    };
    let source = format!("{CAPTURE_PRELUDE}function subject() returns {ret} do\n{body}end\n");
    // Closure `f` can only hold an `edit` of a `let mut`, non-`must` `x` (otherwise `f` itself
    // is the fault). Since SAL 1.1.3 `sal-core` treats `f`'s `edit` capture of a `must` as a
    // move, so `c` captures a moved value; a `c` holding an `edit` of a `must` blocks the later
    // `consume(take x)`; a `read` use of a `must` is refused outright. Such rows agree but
    // cannot isolate the capture rule.
    let unreachable = match (case.aliased_edit, case.must, case.mutable) {
        (true, false, false) => Some("cannot capture immutable binding `x` by `edit`"),
        (true, true, _) => Some("closure captures moved value `x`"),
        (false, true, _) if case.mode == CaptureMode::Edit => Some("while closure `c` captures it"),
        (false, true, _) if case.mode == CaptureMode::Read => Some(MUST_USE),
        _ => None,
    };
    Case { query: case.query(), source, unreachable }
}

fn capture_evidence(reply: &LeanOracleResult) -> &'static [&'static str] {
    match reply {
        LeanOracleResult::Fault(kind) => match kind.as_str() {
            "linearCapture" => &[MUST_USE],
            "immutableEdit" => &["cannot capture immutable binding `x` by `edit`"],
            "aliasConflict" => &["while closure `f` holds an `edit` capture", "while closure `f` captures it"],
            "captureEscape" => &["escaping closure `c` is returned"],
            _ => &[],
        },
        LeanOracleResult::Value(_) => &[],
    }
}

#[test]
fn capture_matrix_check_module_matches_lean() {
    let matrix = CaptureCase::matrix();
    assert_eq!(matrix.len(), 48);
    let cases = matrix.into_iter().map(capture_case).collect::<Vec<_>>();
    let suite = Suite {
        name: "capture",
        faults: &["linearCapture", "immutableEdit", "aliasConflict", "captureEscape", "ledgerViolation"],
        accepts: |_| true,
        evidence: capture_evidence,
        categories: &[
            "linear `must` value `x: Token`",
            "moved value `x`",
            "immutable binding `x`",
            "while closure `f` holds an `edit` capture",
            "while closure `f` captures it",
            "while closure `c` captures it",
            "escaping closure `c` is returned",
        ],
    };
    differential(&suite, &cases);
}

// ---------------------------------------------------------------- `must` ledger

const LEDGER_PRELUDE: &str = "must record Token\n v: Int\nend\nfunction consume(take t: Token) returns Unit do\n consume(take t)\n return\nend\nfunction callOnce(take cb: FnOnce() returns Unit) returns Unit do\n cb()\n return\nend\n";

/// A single-use closure that moves the `must` token `t` (resource `0`).
const TAKE_T: &str = "function() returns Unit do\n  consume(take t)\n end";

/// `(must_ledger actions, SAL body)`: task `0` owns `t`; closures `7` / `8` are `c` / `d`.
fn ledger_shapes() -> Vec<(&'static str, String)> {
    let once = "mint:0:0 capture:0:0:7 invoke:0:7";
    let twice = "mint:0:0 capture:0:0:7 invoke:0:7 invoke:0:7";
    vec![
        // task -> closure -> single invoke (direct, inline literal, through a `take` callee)
        (once, format!(" let c = {TAKE_T}\n c()\n")),
        (once, format!(" ({TAKE_T})()\n")),
        (once, format!(" let c = {TAKE_T}\n callOnce(take c)\n")),
        // double invoke
        (twice, format!(" let c = {TAKE_T}\n c()\n c()\n")),
        (twice, format!(" let c = {TAKE_T}\n callOnce(take c)\n callOnce(take c)\n")),
        // unused closure dropped while it still holds `t`
        ("mint:0:0 capture:0:0:7", format!(" let c = {TAKE_T}\n")),
        // outer `must` used after the capture (before / after the invoke), or captured late
        ("mint:0:0 capture:0:0:7 consume:0:0 invoke:0:7", format!(" let c = {TAKE_T}\n consume(take t)\n c()\n")),
        ("mint:0:0 capture:0:0:7 invoke:0:7 consume:0:0", format!(" let c = {TAKE_T}\n c()\n consume(take t)\n")),
        ("mint:0:0 consume:0:0 capture:0:0:7 invoke:0:7", format!(" consume(take t)\n let c = {TAKE_T}\n c()\n")),
        // two closures capturing the same `must`
        ("mint:0:0 capture:0:0:7 capture:0:0:8 invoke:0:7 invoke:0:8", format!(" let c = {TAKE_T}\n let d = {TAKE_T}\n c()\n d()\n")),
        // no closure: consumed once, twice, or never
        ("mint:0:0 consume:0:0", " consume(take t)\n".to_owned()),
        ("mint:0:0 consume:0:0 consume:0:0", " consume(take t)\n consume(take t)\n".to_owned()),
        ("mint:0:0", String::new()),
    ]
}

fn ledger_evidence(reply: &LeanOracleResult) -> &'static [&'static str] {
    match reply {
        LeanOracleResult::Fault(_) => &["moved value"],
        LeanOracleResult::Value(_) => &["was not consumed before scope exit"],
    }
}

#[test]
fn must_ledger_check_module_matches_lean() {
    let mut cases = Vec::new();
    for (actions, body) in ledger_shapes() {
        // `t` minted by the caller (a `take` parameter) or locally (`let t = Token(...)`).
        let param = format!("{LEDGER_PRELUDE}function subject(take t: Token) returns Unit do\n{body} return\nend\n");
        let local = format!("{LEDGER_PRELUDE}function subject() returns Unit do\n let t = Token(v: 1)\n{body} return\nend\n");
        for source in [param, local] {
            cases.push(Case::new(format!("must_ledger 0 {actions}"), source));
        }
    }
    // A token still held by its task (`OK:1`) or a closure (`OK:2`) at scope exit is leaked.
    let suite = Suite {
        name: "must_ledger",
        faults: &["illegalTransfer", "unknownId"],
        accepts: |holder| holder == "4",
        evidence: ledger_evidence,
        categories: &["moved value", "was not consumed before scope exit"],
    };
    differential(&suite, &cases);
}

// ---------------------------------------------------------------- `may_suspend` polymorphism

/// A SAL effect, the function performing it, and its `SuspendPoly` event mask bit.
type Effect = (&'static str, &'static str, u8);

/// `io` = 2, `log` = 4, `net` = 8, `alloc` = 16 (`suspend` = 1 is derived, never declared).
const EFFECTS: [Effect; 4] = [("io", "doIo", 2), ("log", "doLog", 4), ("net", "doNet", 8), ("alloc", "doAlloc", 16)];

const SUSPEND_PRELUDE: &str = "function doIo() returns Unit effects [io] do\n return\nend\nfunction doLog() returns Unit effects [log] do\n return\nend\nfunction doNet() returns Unit effects [net] do\n return\nend\nfunction doAlloc() returns Unit effects [alloc] do\n return\nend\n";

/// The effects of subset `bits` of [`EFFECTS`].
fn effect_subset(bits: u8) -> Vec<Effect> {
    EFFECTS.iter().enumerate().filter(|(i, _)| bits & (1 << i) != 0).map(|(_, e)| *e).collect()
}

/// The Lean signature mask of a SAL effect set: `may_suspend` (`io` / `net`) adds `suspend`.
fn lean_mask(effects: &[Effect]) -> u8 {
    let mask = effects.iter().fold(0, |mask, e| mask | e.2);
    mask | u8::from(mask & (2 | 8) != 0)
}

/// ` effects [a, b]`, or nothing for a pure signature.
fn effects_clause(effects: &[Effect]) -> String {
    if effects.is_empty() {
        return String::new();
    }
    format!(" effects [{}]", effects.iter().map(|e| e.0).collect::<Vec<_>>().join(", "))
}

/// One statement performing each effect.
fn performs(effects: &[Effect], indent: &str) -> String {
    effects.iter().fold(String::new(), |mut out, e| {
        writeln!(out, "{indent}{}()", e.1).expect("write to String");
        out
    })
}

/// `apply` declares `ho`, performs it, then invokes its callback; `caller` declares `caller`
/// and passes `apply` a callback that performs `cb`, inline or bound by a `let`.
fn suspend_source(caller: &[Effect], ho: &[Effect], cb: &[Effect], via_let: bool) -> String {
    let callback = format!("function(n: Int) returns Int{} do\n{}  return n\n end", effects_clause(cb), performs(cb, "  "));
    let call = if via_let {
        format!(" let cb = {callback}\n return apply(cb, 1)\n")
    } else {
        format!(" return apply({callback}, 1)\n")
    };
    format!(
        "{SUSPEND_PRELUDE}function apply(f: Fn(Int) returns Int, x: Int) returns Int{} do\n{} return f(x)\nend\nfunction caller() returns Int{} do\n{call}end\n",
        effects_clause(ho),
        performs(ho, " "),
        effects_clause(caller)
    )
}

#[test]
fn suspend_poly_check_module_matches_lean() {
    // Exhaustive over every (caller, higher-order, callback) subset of `io, log, net, alloc`.
    let mut cases = Vec::new();
    for caller in 0..16 {
        for ho in 0..16 {
            for cb in 0..16 {
                let (c, h, k) = (effect_subset(caller), effect_subset(ho), effect_subset(cb));
                let query = well_signed_query(lean_mask(&c), lean_mask(&h), lean_mask(&k));
                for via_let in [false, true] {
                    cases.push(Case::new(query.clone(), suspend_source(&c, &h, &k, via_let)));
                }
            }
        }
    }
    assert_eq!(cases.len(), 2 * 16 * 16 * 16);
    let suite = Suite {
        name: "well_signed",
        faults: &["suspendViolation", "effectViolation"],
        accepts: |_| true,
        evidence: |_| &["effect violation"],
        categories: &["effect violation"],
    };
    differential(&suite, &cases);
}
