//! `sal test [flags] <file.sal>`: parse and type-check a module, run every `test "name" ... end`
//! item natively through the Cranelift JIT, and property-test every `law` (see [`crate::prop_exec`]),
//! one status line per item.
//!
//! Each test and law is isolated: a failing `assert` / `assertEq`, runtime trap, or law
//! counterexample is reported as `FAIL` without stopping the others. The process exits
//! successfully iff no selected test or law failed (an empty selection is not a failure).
//!
//! Flags: `--filter <substr>` (tests and laws), `--prop-cases <n>` (default 1000),
//! `--prop-seed <0xhex|u64>`, `--exhaustive-limit <n>` (default 4096), `--no-prop-cache`.
//! `--replay <trace.itf.json>` instead replays a Quint / Apalache ITF trace through the module's
//! state machine (see [`crate::itf_replay`]).

use super::{load_and_check, usage};
use crate::flags::{ArgCursor, require_inputs};
use crate::prop_exec::{LawSource, PropOptions, run_module_laws};
use sal_codegen::jit::run_module_tests_native;
use sal_core::Module;
use sal_core::ast::{Item, qualify};
use std::fmt::Write as _;
use std::process::ExitCode;

/// Parsed `sal test` arguments.
struct TestRequest<'a> {
    filter: Option<&'a str>,
    replay: Option<&'a str>,
    input: Vec<String>,
    prop: PropOptions,
}

/// Parses an unsigned flag value (`0x` hex accepted).
fn parse_flag_u64(flag: &str, value: &str) -> Result<u64, ExitCode> {
    let parsed = match value.strip_prefix("0x").or_else(|| value.strip_prefix("0X")) {
        Some(hex) => u64::from_str_radix(&hex.replace('_', ""), 16),
        None => value.replace('_', "").parse::<u64>(),
    };
    parsed.map_err(|_| {
        eprintln!("`{flag}` expects an unsigned integer (decimal or 0x hex), got `{value}`");
        ExitCode::FAILURE
    })
}

// @sace-calls parse_flag_u64
/// Applies one `--prop-*` / `--exhaustive-limit` flag value.
fn apply_prop_flag(prop: &mut PropOptions, flag: &str, value: &str) -> Result<(), ExitCode> {
    let n = parse_flag_u64(flag, value)?;
    match flag {
        "--prop-cases" => {
            prop.cases = u32::try_from(n).ok().filter(|n| *n > 0).ok_or_else(|| {
                eprintln!("`--prop-cases` must be at least 1 and at most {}", u32::MAX);
                ExitCode::FAILURE
            })?;
        }
        "--prop-seed" => prop.seed = Some(n),
        _ => prop.exhaustive_limit = n,
    }
    Ok(())
}

// @sace-calls apply_prop_flag
// @sace-calls require_inputs
// @sace-calls format_flag
/// Parses `[--filter <s>] [--prop-cases <n>] [--prop-seed <s>] [--exhaustive-limit <n>]
/// [--no-prop-cache] [--replay <trace.itf.json>] <path>...` (every valued flag also accepts
/// `--flag=value`).
fn parse_test_args(args: &[String]) -> Result<TestRequest<'_>, ExitCode> {
    const VALUED: [&str; 5] = ["--filter", "--prop-cases", "--prop-seed", "--exhaustive-limit", "--replay"];
    let (mut filter, mut input, mut prop) = (None, Vec::new(), PropOptions::default());
    let mut replay = None;
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        if VALUED.contains(&flag) {
            let value = cur.value(flag, inline).map_err(|e| {
                eprintln!("{e}");
                ExitCode::FAILURE
            })?;
            if flag == "--filter" {
                filter = Some(value);
            } else if flag == "--replay" {
                replay = Some(value);
            } else {
                apply_prop_flag(&mut prop, flag, value)?;
            }
        } else if flag == "--no-prop-cache" && inline.is_none() {
            prop.cache = false;
        } else if flag.starts_with("--") {
            let shown = crate::flags::format_flag(flag, inline);
            eprintln!("unknown `sal test` flag `{shown}`");
            usage();
            return Err(ExitCode::FAILURE);
        } else {
            input.push(flag.to_owned());
        }
    }
    require_inputs(&input, None)?;
    Ok(TestRequest { filter, replay, input, prop })
}

/// Test / law counts before and after filtering.
struct Selection {
    tests_total: usize,
    tests: usize,
    laws_total: usize,
    laws: usize,
}

/// Drops every `test` / `law` item whose qualified name does not contain `filter`.
fn select_items(module: &mut Module, filter: Option<&str>) -> Selection {
    let count = |module: &Module| {
        let tests = module.items.iter().filter(|i| matches!(i, Item::Test(_))).count();
        (tests, module.items.iter().filter(|i| matches!(i, Item::Law(_))).count())
    };
    let (tests_total, laws_total) = count(module);
    if let Some(needle) = filter {
        module.items.retain(|item| match item {
            Item::Test(test) => qualify(&test.namespace, &test.name).contains(needle),
            Item::Law(law) => qualify(&law.namespace, &law.name).contains(needle),
            _ => true,
        });
    }
    let (tests, laws) = count(module);
    Selection { tests_total, tests, laws_total, laws }
}

/// Strips the runner's redundant ``test `name` failed: `` prefix from a failure message.
fn failure_reason<'a>(name: &str, message: &'a str) -> &'a str {
    let prefix = format!("test `{name}` failed: ");
    message.strip_prefix(prefix.as_str()).map_or(message, |reason| reason)
}

// @sace-calls failure_reason
/// Runs the selected `test` items; returns `(passed, failed)`.
fn run_tests(module: &Module) -> Result<(usize, usize), ExitCode> {
    let outcomes = run_module_tests_native(module).map_err(|e| {
        eprintln!("native codegen error: {e}");
        ExitCode::FAILURE
    })?;
    let mut failed = 0usize;
    for (name, outcome) in &outcomes {
        match outcome {
            Ok(()) => crate::output::line!("PASS test  {name}"),
            Err(message) => {
                failed += 1;
                crate::output::line!("FAIL test  {name}: {}", failure_reason(name, message));
            }
        }
    }
    Ok((outcomes.len() - failed, failed))
}

// @sace-calls parse_test_args
// @sace-calls select_items
// @sace-calls run_tests
// @sace-calls run_module_laws
// @sace-calls cmd_replay
/// Entry point for `sal test`.
pub(crate) fn cmd_test(args: &[String]) -> ExitCode {
    let Ok(req) = parse_test_args(args) else {
        return ExitCode::FAILURE;
    };
    if let Some(trace) = req.replay {
        return crate::itf_replay::cmd_replay(trace, &req.input);
    }
    let Ok(crate::source::Loaded { mut module, anchor, .. }) = load_and_check(&req.input) else {
        return ExitCode::FAILURE;
    };
    let label = if req.input.is_empty() { "--stdlib".to_string() } else { req.input.join(" ").replace(['\r', '\n'], " ") };
    let sel = select_items(&mut module, req.filter);
    let total = sel.tests_total + sel.laws_total;
    let laws_note = |n: usize| if n == 0 { String::new() } else { format!(" and {n} law(s)") };
    if total == 0 {
        crate::output::line!("no tests found in `{label}`");
        crate::output::line!("0 passed, 0 failed");
        return ExitCode::SUCCESS;
    }
    if sel.tests + sel.laws == 0 {
        let needle = req.filter.map_or("", |f| f);
        crate::output::line!("no tests match filter `{needle}` ({} test(s){} in `{label}`)", sel.tests_total, laws_note(sel.laws_total));
        crate::output::line!("0 passed, 0 failed, {total} filtered out");
        return ExitCode::SUCCESS;
    }
    crate::output::line!("running {} test(s){} from `{label}`", sel.tests, laws_note(sel.laws));
    let (mut passed, mut failed, mut skipped) = (0usize, 0usize, 0usize);
    if sel.tests > 0 {
        let Ok((p, f)) = run_tests(&module) else { return ExitCode::FAILURE };
        (passed, failed) = (p, f);
    }
    if sel.laws > 0 {
        let src = LawSource { anchor: &anchor, inputs: &req.input };
        let Ok(laws) = run_module_laws(&module, &src, &req.prop) else { return ExitCode::FAILURE };
        passed += laws.passed + laws.exhausted;
        failed += laws.failed;
        skipped = laws.skipped;
    }
    let mut summary = format!("{passed} passed, {failed} failed");
    if skipped > 0 {
        let _ = write!(summary, ", {skipped} skipped");
    }
    let filtered = total - sel.tests - sel.laws;
    if filtered > 0 {
        let _ = write!(summary, ", {filtered} filtered out");
    }
    crate::output::line!("{summary}");
    if failed == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
