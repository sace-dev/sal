use super::project;
use crate::diff_exec::run_cmd_with_timeout;
use crate::metamorphic::checked;
use crate::sal_interp::{EvalOutcome, EvalValue, eval_checked_module};
use sace_engine::LanguageAdapter;
use sace_model::Snapshot;
use sal_codegen::compile_module_wasm;
use sal_sace::{SalAdapter, SalValidationCache, plan_work_set};
use std::collections::{BTreeMap, BTreeSet};
use std::process::Command;
use std::sync::{Arc, RwLock, mpsc};
use std::time::Duration;

const ENTRY: &str = "function entry() returns Int effects [ffi] do return middle() end\n";
const MIDDLE: &str = "function middle() returns Int effects [ffi] do return leaf() * 1000 + leaf() end\n";
const LEAF_ID: &str = "sal:value:leaf";
const WORKERS: usize = 4;
const BUDGET: Duration = Duration::from_secs(5);

const RUN_LINKED: &str = r"
const fs = require('node:fs');
const [callerBytes, calleeBytes] = fs.readFileSync(0, 'utf8').split('\n');
const callee = new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(calleeBytes, 'hex')));
const caller = new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(callerBytes, 'hex')), {
    env: { leaf: callee.exports.leaf }
});
process.stdout.write(String(caller.exports.entry()));
";

fn leaf(value: i64) -> String {
    format!("function leaf() returns Int do return {value} end\n")
}

fn compile(source: &str) -> Result<String, String> {
    use std::fmt::Write as _;
    let module = checked(source)?;
    let artifact = compile_module_wasm(&module).map_err(|error| error.to_string())?;
    let mut hex = String::with_capacity(artifact.bytes.len() * 2);
    for byte in artifact.bytes {
        write!(hex, "{byte:02x}").map_err(|error| error.to_string())?;
    }
    Ok(hex)
}

fn oracle(snapshot: &Snapshot) -> Result<i64, String> {
    let module = checked(&project(snapshot)?)?;
    match eval_checked_module(&module, "entry", 100_000)? {
        EvalOutcome::Value(EvalValue::Int(value)) => Ok(value),
        other => Err(format!("hot-swap entry oracle returned {other:?}")),
    }
}

fn edit_leaf(before: &Snapshot) -> Result<(Snapshot, Arc<str>), String> {
    let mut after = before.clone();
    let mut updated = after.symbols.get(LEAF_ID).cloned().ok_or("missing leaf")?;
    let old_contract = updated.contract.clone();
    let old_hash = updated.body_hash.clone();
    updated.body = leaf(29);
    let (refs, contract) = SalAdapter::new().analyze_symbol(&after, &updated)?;
    if contract.contract_hash != old_contract.contract_hash || refs != updated.refs {
        return Err("body-only leaf edit changed its contract or refs".into());
    }
    updated.refs = refs;
    updated.contract = contract;
    updated.rehash();
    if updated.body_hash == old_hash {
        return Err("leaf edit did not change its body hash".into());
    }
    after.symbols.insert(LEAF_ID.to_string(), updated.clone());
    let edited = BTreeSet::from([LEAF_ID.to_string()]);
    let work = plan_work_set(before, &after, &edited);
    if work != edited {
        return Err(format!(
            "body-only edit scheduled {work:?}, expected only leaf"
        ));
    }
    let mut cache = SalValidationCache::new();
    cache
        .validate_scoped_cached(before, &edited)
        .map_err(|error| format!("{error:?}"))?;
    let report = cache
        .validate_scoped_cached(&after, &work)
        .map_err(|error| format!("{error:?}"))?;
    if report.checked_count != 1 || report.cache_misses != 1 {
        return Err(format!(
            "body-only edit did not recheck exactly one symbol: {report:?}"
        ));
    }
    Ok((after, Arc::from(compile(&updated.body)?)))
}

fn execute(caller: &str, leaf_artifact: &str) -> Result<i64, String> {
    let input = format!("{caller}\n{leaf_artifact}");
    let output = run_cmd_with_timeout(
        Command::new("node").args(["-e", RUN_LINKED]),
        Some(input.as_bytes()),
        BUDGET,
        "linked WASM entry",
    )?;
    if !output.status.success() {
        return Err(format!(
            "linked WASM entry {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    String::from_utf8_lossy(&output.stdout)
        .parse::<i64>()
        .map_err(|error| error.to_string())
}

fn read_live(live: &RwLock<Arc<str>>) -> Result<Arc<str>, String> {
    let guard = live.read().map_err(|error| error.to_string())?;
    Ok(Arc::clone(&guard))
}

fn execute_during_swap(
    caller: &str,
    live: &RwLock<Arc<str>>,
    started: &mpsc::Sender<()>,
    settled: &mpsc::Receiver<i64>,
    old_value: i64,
) -> Result<(), String> {
    let pinned = read_live(live)?;
    started.send(()).map_err(|error| error.to_string())?;
    if execute(caller, &pinned)? != old_value {
        return Err("the first call did not observe the pinned old version".into());
    }

    let mut observed = Vec::new();
    for _ in 0..4 {
        let snapshot = read_live(live)?;
        observed.push(execute(caller, &snapshot)?);
    }
    let new_value = settled
        .recv_timeout(BUDGET)
        .map_err(|error| error.to_string())?;
    if old_value == new_value
        || observed
            .iter()
            .any(|&value| value != old_value && value != new_value)
    {
        return Err(format!(
            "torn execution: {observed:?}, expected {old_value} or {new_value}"
        ));
    }
    if execute(caller, &pinned)? != old_value {
        return Err("a pre-publication pin changed after the swap".into());
    }
    for _ in 0..3 {
        if execute(caller, &read_live(live)?)? != new_value {
            return Err(format!("post-swap call did not return {new_value}"));
        }
    }
    Ok(())
}

/// Exercise SACE body-only validation and real cross-module WASM calls while
/// publishing an independently compiled callee. The harness owns publication
/// and pins one immutable callee per entry invocation.
///
/// # Errors
/// Returns an error on compiler or worker failure, a torn result, or a stale
/// result after publication.
pub fn check_live_hotswap_execution() -> Result<usize, String> {
    let before = SalAdapter::import_map(&BTreeMap::from([
        ("entry.sal".into(), ENTRY.into()),
        ("middle.sal".into(), MIDDLE.into()),
        ("leaf.sal".into(), leaf(17)),
    ]))?;
    let initial = before.symbols.get(LEAF_ID).ok_or("missing leaf")?;
    let old_value = oracle(&before)?;
    let caller = compile(&format!(
        "{ENTRY}{MIDDLE}extern function leaf() returns Int effects [ffi]\n"
    ))?;
    let pinned: Arc<str> = Arc::from(compile(&initial.body)?);
    let live = RwLock::new(pinned);
    let (started, ready) = mpsc::channel();

    std::thread::scope(|scope| {
        let mut workers = Vec::with_capacity(WORKERS);
        let mut notifications = Vec::with_capacity(WORKERS);
        for _ in 0..WORKERS {
            let (publish, settled) = mpsc::channel();
            notifications.push(publish);
            let (caller, live, started) = (&caller, &live, started.clone());
            workers.push(scope.spawn(move || {
                execute_during_swap(caller, live, &started, &settled, old_value)
            }));
        }
        drop(started);
        for _ in 0..WORKERS {
            ready
                .recv_timeout(BUDGET)
                .map_err(|error| error.to_string())?;
        }
        let (after, next) = edit_leaf(&before)?;
        let changed = oracle(&after)?;
        *live.write().map_err(|error| error.to_string())? = next;
        for publish in notifications {
            // A worker may already have exited with a more specific execution error.
            let _ = publish.send(changed);
        }
        for worker in workers {
            worker
                .join()
                .map_err(|_| "hot-swap worker panicked".to_string())??;
        }
        Ok(WORKERS)
    })
}
