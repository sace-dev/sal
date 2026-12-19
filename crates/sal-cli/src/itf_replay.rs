//! `sal test --replay <trace.itf.json> <file.sal>`: replay a Quint / Apalache ITF trace (for
//! example a counterexample) through the real JIT-compiled SAL state machine.
//!
//! State 0 comes from `init(..)` (or the function named by its `mbt::actionTaken`); every later
//! state `k` applies the SAL function named by its `mbt::actionTaken` (`step` without one) to
//! state `k - 1`, passing the state's `mbt::nondetPicks` as the remaining arguments by name.
//! The trace variables must be exactly the fields of the state record that `init` returns.
//! After each step the replay checks, in order, that the transition did not trap (failed `requires` /
//! `ensures`, overflow, bounds, ..), that every trace variable equals the JIT-computed field,
//! and that every invariant `inv<Name>(s: State) returns Bool` or
//! `invariant<Name>(s: State) returns Bool` holds. The first failing state
//! is reported with its index, action and the trap, the expected-vs-actual diff or the
//! violated invariant, and `sal test` exits non-zero. A trap names its SAL source location and
//! the failing clause or expression (see `sal_mir::trap_site`); a trap while reading a trace
//! variable back names that field, and a trap inside generated code is located in
//! `<replay harness>`.
//!
//! ```text
//! replaying 3 state(s) of `vault.itf.json` against `vault.sal` (state `Vault`, invariants: invTotalNonNegative)
//! PASS state 0  init()
//! PASS state 1  deposit(amount = 1500000000)
//! FAIL state 2  deposit(amount = 1500000000): `deposit` trapped: overflow at vault.sal:9:3 in `deposit` (`v.total + amount`)
//! replay: 2 passed, 1 failed (state 2, action `deposit`)
//! ```

use std::fmt::Write as _;
use std::process::ExitCode;

mod parse;
mod plan;
mod shape;

use plan::{Check, Leaf, Observe, Plan, StepPlan};
use sal_codegen::jit::{CompiledModule, JitError, compile_module_native_located};
use sal_core::ast::{AstChild, Item, Stmt};
use sal_mir::debug_map::DebugSources;

/// Largest accepted `.itf.json` file.
const MAX_TRACE_BYTES: u64 = 64 * 1024 * 1024;

/// The verdict of one replayed state.
enum Verdict {
    Pass,
    Fail(Vec<String>),
}

// @sace-calls parse_trace
/// Reads and parses the trace at `path`.
fn read_trace(path: &str) -> Result<parse::ItfTrace, String> {
    let meta = std::fs::metadata(path).map_err(|e| format!("cannot read ITF trace `{path}`: {e}"))?;
    if !meta.is_file() || meta.len() > MAX_TRACE_BYTES {
        return Err(format!("ITF trace `{path}` must be a regular file of at most {MAX_TRACE_BYTES} bytes"));
    }
    let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read ITF trace `{path}`: {e}"))?;
    parse::parse_trace(&text).map_err(|e| format!("invalid ITF trace `{path}`: {e}"))
}

/// Numbered generated-harness lines around `line` (1-based), for internal checker errors.
fn harness_excerpt(source: &str, line: u32) -> String {
    let line = usize::try_from(line).unwrap_or(0);
    let lines: Vec<&str> = source.lines().collect();
    let from = line.saturating_sub(3);
    let to = line.saturating_add(2).min(lines.len());
    let mut out = String::new();
    for (i, text) in lines.get(from..to).unwrap_or_default().iter().enumerate() {
        let _ = writeln!(out, "    {:>5} | {text}", from + i + 1);
    }
    out
}

// @sace-calls harness_excerpt
// @sace-calls harness_offset
// @sace-calls check_module_native_owned
// @sace-calls compile_module_native_located
/// Type-checks the generated harness together with the user's module (whose joined lines map
/// to files by `sources`) and JIT-compiles it with located traps.
fn compile_harness(mut module: sal_core::Module, plan: &Plan, sources: &DebugSources) -> Result<CompiledModule, String> {
    let offset = harness_offset(&module, sources);
    let pad = "\n".repeat(usize::try_from(offset).unwrap_or(0));
    let harness = sal_core::parse_module(&format!("{pad}{}", plan.source)).map_err(|e| format!("internal error: the generated replay harness does not parse: {e}"))?;
    module.items.extend(harness.items);
    let checked = sal_core::check_module_native_owned(module).map_err(|err| {
        let mut out = String::from("internal error: the generated replay harness does not type-check:");
        for d in err.diagnostics.iter().take(5) {
            let line = d.line.saturating_sub(offset);
            let _ = write!(out, "\n  harness line {line}: {}\n{}", d.message, harness_excerpt(&plan.source, line));
        }
        out
    })?;
    let mut sources = sources.clone();
    sources.starts.insert(offset.saturating_add(1), HARNESS_FILE.to_string());
    let entries: Vec<&str> = plan.probes.iter().map(String::as_str).collect();
    compile_module_native_located(&checked, Some(&entries), &sources).map_err(|e| format!("native codegen error: {e}"))
}

/// Runs probe `name`: `Ok(Ok(v))`, `Ok(Err(trap))` for a SAL runtime trap, `Err` otherwise.
fn call(compiled: &CompiledModule, name: &str) -> Result<Result<i64, String>, String> {
    sal_codegen::runtime::reset_runtime_state();
    match compiled.call_i64(name, &[]) {
        Ok(v) => Ok(Ok(v)),
        Err(JitError::RuntimeTrap { message, .. }) => Ok(Err(message)),
        Err(e) => Err(format!("native error running replay probe `{name}`: {e}")),
    }
}

/// `want` / `got` of a probe shown as a SAL value.
fn observed(observe: &Observe, v: i128) -> String {
    match observe {
        Observe::Int => v.to_string(),
        Observe::Bool => (v != 0).to_string(),
        Observe::Tag(names) => usize::try_from(v).ok().and_then(|i| names.get(i)).map_or_else(|| format!("<variant {v}>"), Clone::clone),
        Observe::Eq => "a different value".to_string(),
    }
}

// @sace-calls call
// @sace-calls observed
/// Compares every leaf of `step`; returns the diff lines, or `(field path, trap)` of the first
/// probe that trapped while reading a field back.
fn diff_leaves(compiled: &CompiledModule, leaves: &[Leaf]) -> Result<Result<Vec<String>, (String, String)>, String> {
    let mut mismatched = vec![false; leaves.len()];
    let mut diff = Vec::new();
    for (i, leaf) in leaves.iter().enumerate() {
        if leaf.guard.is_some_and(|g| mismatched.get(g).copied().unwrap_or(true)) {
            mismatched[i] = true;
            continue;
        }
        let line = match &leaf.check {
            Check::Static(why) => Some(format!("{}: the trace has {}, which the SAL state cannot hold: {why}", leaf.path, leaf.shown)),
            Check::Probe { probe, observe, want } => match call(compiled, probe)? {
                Err(trap) => return Ok(Err((leaf.path.clone(), trap))),
                Ok(got) if i128::from(got) == *want => None,
                Ok(got) => Some(format!("{}: expected {}, actual {}", leaf.path, leaf.shown, observed(observe, i128::from(got)))),
            },
        };
        if let Some(line) = line {
            mismatched[i] = true;
            diff.push(line);
        }
    }
    Ok(Ok(diff))
}

// @sace-calls diff_leaves
// @sace-calls call
/// Replays one state.
fn run_step(compiled: &CompiledModule, step: &StepPlan) -> Result<Verdict, String> {
    if let Some(why) = &step.blocked {
        return Ok(Verdict::Fail(vec![format!("cannot replay action `{}`: {why}", step.action)]));
    }
    if let Err(trap) = call(compiled, &step.exec)? {
        return Ok(Verdict::Fail(vec![format!("`{}` trapped: {trap}", step.action)]));
    }
    let diff = match diff_leaves(compiled, &step.leaves)? {
        Err((path, trap)) => return Ok(Verdict::Fail(vec![format!("field `{path}` trapped while observing `{}`: {trap}", step.action)])),
        Ok(diff) => diff,
    };
    if !diff.is_empty() {
        let mut lines = vec!["the SAL state diverges from the trace".to_string()];
        lines.extend(diff);
        return Ok(Verdict::Fail(lines));
    }
    for (inv, probe) in &step.invariants {
        match call(compiled, probe)? {
            Ok(1) => {}
            Ok(_) => return Ok(Verdict::Fail(vec![format!("invariant `{inv}` is violated")])),
            Err(trap) => return Ok(Verdict::Fail(vec![format!("invariant `{inv}` trapped: {trap}")])),
        }
    }
    Ok(Verdict::Pass)
}

// @sace-calls read_trace
// @sace-calls build
// @sace-calls compile_harness
// @sace-calls run_step
/// Replays the trace at `path` against the module loaded from `inputs`; `Ok(true)` on a pass.
fn replay(path: &str, inputs: &[String]) -> Result<Result<bool, ExitCode>, String> {
    let trace = read_trace(path)?;
    let Ok(loaded) = crate::load_and_check(inputs) else {
        return Ok(Err(ExitCode::FAILURE));
    };
    let plan = plan::build(&loaded.module, &trace).map_err(|e| format!("cannot replay `{path}`: {e}"))?;
    let compiled = compile_harness(loaded.module, &plan, &loaded.sources)?;
    let label = inputs.join(" ").replace(['\r', '\n'], " ");
    let invariants = if plan.invariants.is_empty() { "no invariants".to_string() } else { format!("invariants: {}", plan.invariants.join(", ")) };
    let total = trace.states.len();
    crate::output::line!("replaying {total} state(s) of `{path}` against `{label}` (state `{}`, {invariants})", plan.state);
    for (k, step) in plan.steps.iter().enumerate() {
        match run_step(&compiled, step)? {
            Verdict::Pass => crate::output::line!("PASS state {k}  {}", step.call),
            Verdict::Fail(lines) => {
                let (head, rest) = lines.split_first().map_or(("failed", &[][..]), |(h, r)| (h.as_str(), r));
                crate::output::line!("FAIL state {k}  {}: {head}", step.call);
                for line in rest {
                    crate::output::line!("    {line}");
                }
                let skipped = total.saturating_sub(k + 1);
                let note = if skipped == 0 { String::new() } else { format!(", {skipped} not replayed") };
                crate::output::line!("replay: {k} passed, 1 failed{note} (state {k}, action `{}`)", step.action);
                return Ok(Ok(false));
            }
        }
    }
    crate::output::line!("replay: {total} passed, 0 failed ({} invariant check(s) per state)", plan.invariants.len());
    Ok(Ok(true))
}

// @sace-calls replay
/// Entry point of `sal test --replay <trace> <path>...`.
pub(crate) fn cmd_replay(trace: &str, inputs: &[String]) -> ExitCode {
    match replay(trace, inputs) {
        Ok(Ok(true)) => ExitCode::SUCCESS,
        Ok(Ok(false)) => ExitCode::FAILURE,
        Ok(Err(code)) => code,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

/// Source file the trap sites of the generated harness report.
const HARNESS_FILE: &str = "<replay harness>";

// @sace-calls max_block_line
/// A line past every function of the user's joined `module` and past its last source file
/// (`sources`): the harness is parsed below it, so its trap sites never alias user lines.
fn harness_offset(module: &sal_core::Module, sources: &DebugSources) -> u32 {
    let fns = module.items.iter().filter_map(|item| match item {
        Item::Fn(f) => Some(f.sig.span.line.max(max_block_line(&f.body))),
        _ => None,
    });
    let last_file = sources.starts.iter().next_back().and_then(|(&start, file)| {
        let lines = std::fs::read_to_string(file).ok()?.lines().count();
        Some(start.saturating_add(u32::try_from(lines).unwrap_or(u32::MAX)))
    });
    fns.chain(last_file).max().unwrap_or(0).saturating_add(1)
}

// @sace-calls max_block_line
/// Last source line any statement of `stmts` (nested blocks included) starts on.
fn max_block_line(stmts: &[Stmt]) -> u32 {
    let mut max = 0;
    for stmt in stmts {
        max = max.max(stmt.span().line);
        stmt.visit_children(|child| {
            if let AstChild::Block(inner) = child {
                max = max.max(max_block_line(inner));
            }
        });
    }
    max
}

#[cfg(test)]
mod tests {
    use super::plan::{Check, Leaf, Observe, StepPlan};
    use super::{DebugSources, Verdict, compile_module_native_located, run_step};

    const SRC: &str = "function ok() returns Int64\n  return 0\nend\nfunction readBalance() returns Int64\n  let big = 9223372036854775807\n  return big + 1\nend\n";

    // @sace-calls run_step
    // @sace-calls compile_module_native_located
    #[test]
    fn a_trapping_field_probe_or_invariant_names_the_field_and_the_sal_location() -> Result<(), String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        let checked = sal_core::check_module_native_owned(module).map_err(|_| "SRC must type-check".to_string())?;
        let compiled = compile_module_native_located(&checked, None, &DebugSources::default()).map_err(|e| e.to_string())?;
        let leaf = Leaf { path: "vault.balance".into(), shown: "1".into(), check: Check::Probe { probe: "readBalance".into(), observe: Observe::Int, want: 1 }, guard: None };
        let step = StepPlan { call: "deposit()".into(), action: "deposit".into(), exec: "ok".into(), leaves: vec![leaf], invariants: Vec::new(), blocked: None };
        let Verdict::Fail(lines) = run_step(&compiled, &step)? else { return Err("a trapping probe must fail the state".into()) };
        assert_eq!(lines, ["field `vault.balance` trapped while observing `deposit`: overflow at line 6:3 in `readBalance` (`big + 1`)"]);
        let step = StepPlan { leaves: Vec::new(), invariants: vec![("invFits".into(), "readBalance".into())], ..step };
        let Verdict::Fail(lines) = run_step(&compiled, &step)? else { return Err("a trapping invariant must fail the state".into()) };
        assert_eq!(lines, ["invariant `invFits` trapped: overflow at line 6:3 in `readBalance` (`big + 1`)"]);
        let step = StepPlan { invariants: Vec::new(), exec: "readBalance".into(), ..step };
        let Verdict::Fail(lines) = run_step(&compiled, &step)? else { return Err("a trapping action must fail the state".into()) };
        assert_eq!(lines, ["`deposit` trapped: overflow at line 6:3 in `readBalance` (`big + 1`)"]);
        Ok(())
    }
}
