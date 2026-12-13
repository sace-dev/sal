//! `sal prove [--cache-dir <dir>] [--no-cache] [--solver auto|rust|bitwuzla|z3|cross] [--jobs N]
//! [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--entry <fn>]... <file.sal>`: proves
//! every obligation of
//! a module (see `sal-prove`): the property pre-filter (JIT law harnesses) refutes broken laws
//! first, Tier 0 and the SMT solvers discharge what they can, `--lean` upgrades what the Lean
//! kernel proves to `kernel`, and verdicts of unchanged functions come from the authenticated
//! proof cache (`.sal-cache/proofs/v1/` next to the source). Exits nonzero when anything is
//! refuted or a soundness check fails; unknown obligations are reported, not fatal. Facts files
//! are HMAC-signed under the per-user cache key (`sal build --proofs` verifies them), and laws
//! that `--entry` leaves out are named in a note.

use crate::lean_cmd::lean_skipped_laws;
use crate::prove_lean::lean_prove_isolated;
use sal_codegen::emit::{lean_proof_name, lean_rt_prelude_text};
use crate::load_and_check;
use crate::prop_exec::JitLawExecutor;
use sal_codegen::jit::{LawHarnessModule, compile_law_harnesses_native};
use sal_codegen::mir::props::LawHarnessEntry;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{FirModule, SitePart, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;
use sal_prop::CaseExecutor;
use sal_prove::cache::hmac::hmac_load_or_create_key;
use sal_prove::cache::{FsProofCache, cache_keys, cache_lookup, cache_store, lean_prelude_id};
use sal_prove::facts_sig::sign_facts;
use sal_prove::smt::pool::{SolverChoice, detect_solver, plan_solvers, process_spawner};
use sal_prove::{ObligationVerdict, PrefilterLaw, ProveInput, ProveOptions, ProveReport, SmtConfig, SmtEngine, TrustLevel, prove_module_cached};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{Duration, Instant};

const PROVE_USAGE: &str = "usage: sal prove [--cache-dir <dir>] [--no-cache] [--solver auto|rust|bitwuzla|z3|cross] [--jobs N] [--timeout-ms N] [--lean] [--json] [--emit-facts <path>] [--entry <fn>]... <path>...";

struct ProveRequest {
    cache_dir: Option<PathBuf>,
    no_cache: bool,
    solver: SolverChoice,
    jobs: usize,
    timeout: Option<Duration>,
    lean: bool,
    json: bool,
    emit_facts: Option<PathBuf>,
    entries: Vec<String>,
    input: Vec<String>,
}

/// Parses `sal prove` flags.
fn prove_flags(args: &[String]) -> Result<ProveRequest, String> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let mut req = ProveRequest { cache_dir: None, no_cache: false, solver: SolverChoice::Auto, jobs, timeout: None, lean: false, json: false, emit_facts: None, entries: Vec::new(), input: Vec::new() };
    let mut it = args.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or_else(|| format!("`{arg}` needs a value"));
        match arg.as_str() {
            "--cache-dir" => req.cache_dir = Some(PathBuf::from(value()?)),
            "--no-cache" => req.no_cache = true,
            "--solver" => {
                let v = value()?;
                req.solver = SolverChoice::parse(&v).ok_or_else(|| format!("unknown solver `{v}` (expected auto, rust, bitwuzla, z3, cross)"))?;
            }
            "--jobs" => req.jobs = value()?.parse().ok().filter(|n| *n > 0).ok_or("`--jobs` needs a positive integer")?,
            "--timeout-ms" => req.timeout = Some(Duration::from_millis(value()?.parse().map_err(|_| "`--timeout-ms` needs an integer")?)),
            "--lean" => req.lean = true,
            "--json" => req.json = true,
            "--emit-facts" => req.emit_facts = Some(PathBuf::from(value()?)),
            "--entry" => req.entries.push(value()?),
            flag if flag.starts_with('-') => return Err(format!("unknown `sal prove` flag `{flag}`")),
            path => req.input.push(path.to_owned()),
        }
    }
    if req.input.is_empty() {
        return Err(PROVE_USAGE.to_string());
    }
    Ok(req)
}

/// The version of the Lean check behind cached `kernel` verdicts (part of every cache key): a
/// verdict of an older, weaker check is never replayed.
const LEAN_CHECK_ID: &str = "lean-check[kernel-env+json-span-v2+bounded-v1+loops-v3]";

/// The obligation ids a Lean theorem (relative to the namespace) discharges: `f.noFault` every
/// body site of `f`, `f.ensures_<i>_holds` every site of `f`'s `ensures` clause `i`, and a law
/// theorem (`L`, or `L.holds_<i>`) every site of the law's `ensures` clause (all under
/// `«$SalProof»`, see [`lean_proof_name`]; nothing else discharges anything).
// @sace-calls lean_proof_name
fn prove_kernel_targets(fir: &FirModule, theorem: &str) -> Vec<String> {
    let lean = |name: &str| lean_proof_name(name, "");
    let sites = |owner: &str, sites: &[sal_mir::fir::ObligationSite], keep: &dyn Fn(&sal_mir::fir::ObligationSite) -> bool| -> Vec<String> {
        sites.iter().filter(|s| keep(s)).map(|s| format!("{owner}#s{}", s.id.0)).collect()
    };
    for f in &fir.functions {
        let n = lean(&f.name);
        if theorem.strip_prefix(&n) == Some(".«$total»") {
            return sites(&f.name, &f.sites, &|s| matches!(s.part, SitePart::Body | SitePart::Ensures(_)));
        }
        if theorem.strip_prefix(&n) == Some(".noFault") {
            return sites(&f.name, &f.sites, &|s| s.part == SitePart::Body);
        }
        let clause = theorem.strip_prefix(&n).and_then(|r| r.strip_prefix(".ensures_")).and_then(|r| r.strip_suffix("_holds")).and_then(|i| i.parse::<u32>().ok());
        if let Some(i) = clause {
            return sites(&f.name, &f.sites, &|s| s.part == SitePart::Ensures(i));
        }
    }
    for l in &fir.laws {
        let n = lean(&l.name);
        let clause = if theorem == n && l.ensures.len() == 1 { l.ensures.first().map(|c| c.index) } else { theorem.strip_prefix(&n).and_then(|r| r.strip_prefix(".holds_")).and_then(|i| i.parse().ok()) };
        if let Some(i) = clause {
            return sites(&l.name, &l.sites, &|s| s.part == SitePart::Ensures(i));
        }
    }
    Vec::new()
}

/// `true` when `--lean` still has work: some site a kernel theorem could cover is not
/// kernel-proved yet.
fn prove_lean_needed(fir: &FirModule, report: &ProveReport) -> bool {
    let coverable = |owner: &str, site: &sal_mir::fir::ObligationSite| fir.law(owner).is_some() || site.part == SitePart::Body || matches!(site.part, SitePart::Ensures(_) | SitePart::Requires(_));
    report.results.iter().any(|r| coverable(&r.obligation.owner, &r.obligation.site) && !matches!(r.verdict, ObligationVerdict::Proved(TrustLevel::Kernel) | ObligationVerdict::Refuted { .. }))
}

// @sace-calls prove_kernel_targets
/// Upgrades every obligation a Lean theorem or per-site goal discharges to `kernel` (a kernel
/// proof of a refuted obligation is a soundness error).
fn prove_apply_kernel(fir: &FirModule, theorems: &[String], sites: &std::collections::BTreeSet<(String, sal_mir::fir::SiteId)>, report: &mut ProveReport) {
    let mut ids: std::collections::BTreeSet<String> = theorems.iter().flat_map(|t| prove_kernel_targets(fir, t)).collect();
    ids.extend(sites.iter().map(|(owner, s)| format!("{owner}#s{}", s.0)));
    for r in report.results.iter_mut().filter(|r| ids.contains(&r.obligation.id())) {
        if let ObligationVerdict::Refuted { counterexample, .. } = &r.verdict {
            report.soundness_errors.push(format!("`{}` is proved by the Lean kernel but refuted by {counterexample}", r.obligation.id()));
            continue;
        }
        if r.verdict != ObligationVerdict::Proved(TrustLevel::Kernel) {
            r.verdict = ObligationVerdict::Proved(TrustLevel::Kernel);
            r.cached = false;
        }
    }
}

// @sace-calls fir_fn_hash
/// The facts `sal build --proofs` may elide on: every function's `FIR` hash and its sites proved
/// at `kernel` / `tier0` (certified) or `smt2` (two solvers). A soundness error yields none.
fn prove_facts(fir: &FirModule, report: &ProveReport) -> ProvedFacts {
    let mut facts = ProvedFacts::default();
    if !report.soundness_errors.is_empty() {
        return facts;
    }
    for f in &fir.functions {
        let prefix = format!("{}#s", f.name);
        let mut ff = FnFacts { fir_hash: fir_fn_hash(fir, f), elide_sites: std::collections::BTreeMap::new() };
        for r in report.results.iter().filter(|r| r.obligation.owner == f.name) {
            let trust = match r.verdict {
                ObligationVerdict::Proved(TrustLevel::Kernel | TrustLevel::Tier0) => FactTrust::Certified,
                ObligationVerdict::Proved(TrustLevel::Smt2) => FactTrust::SmtChecked,
                _ => continue,
            };
            if r.obligation.id().starts_with(&prefix) {
                ff.elide_sites.insert(r.obligation.site.id, trust);
            }
        }
        facts.functions.insert(f.name.clone(), ff);
    }
    facts
}

// @sace-calls prove_facts
// @sace-calls hmac_load_or_create_key
// @sace-calls sign_facts
/// Writes the HMAC-signed facts of `report` to `path`; returns the report note.
fn prove_write_facts(path: &Path, fir: &FirModule, report: &ProveReport, bytes: &std::collections::BTreeSet<(String, sal_mir::fir::SiteId)>) -> Result<String, String> {
    let mut facts = prove_facts(fir, report);
    for (owner, site) in bytes {
        if let Some(trust) = facts.functions.get_mut(owner).and_then(|f| f.elide_sites.get_mut(site))
            && *trust == FactTrust::Certified
        {
            *trust = FactTrust::CertifiedByte;
        }
    }
    let key = hmac_load_or_create_key().map_err(|e| format!("cannot sign facts: {e}"))?;
    std::fs::write(path, sign_facts(&facts, &key)).map_err(|e| format!("cannot write {}: {e}", path.display().to_string().replace(['\r', '\n'], " ")))?;
    Ok(format!("wrote HMAC-signed facts for {} function(s) to {}", facts.functions.len(), path.display().to_string().replace(['\r', '\n'], " ")))
}

/// The proof cache of `req` (`None`: disabled), with a note when entries cannot be trusted.
fn prove_cache(req: &ProveRequest, anchor: &Path, notes: &mut Vec<String>) -> Option<FsProofCache> {
    if req.no_cache {
        return None;
    }
    let root = match &req.cache_dir {
        Some(dir) => dir.clone(),
        None => anchor.parent()?.join(".sal-cache"),
    };
    match hmac_load_or_create_key() {
        Ok(k) => Some(FsProofCache::new(&root, Some(k))),
        Err(e) => {
            notes.push(format!("proof cache disabled: {e}"));
            None
        }
    }
}

// @sace-calls prove_flags
// @sace-calls prove_cache
// @sace-calls prove_lean_needed
// @sace-calls prove_apply_kernel
// @sace-calls lean_prove_isolated
// @sace-calls compile_law_harnesses_native
// @sace-calls prove_write_facts
// @sace-calls lean_skipped_laws
// @sace-calls lean_prelude_id
// @sace-calls lean_rt_prelude_text
/// `sal prove ...` (arguments after `prove`).
pub(crate) fn cmd_prove(args: &[String]) -> ExitCode {
    let req = match prove_flags(args) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("{e}");
            return ExitCode::FAILURE;
        }
    };
    let start = Instant::now();
    let Ok(crate::source::Loaded { module, anchor, .. }) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    let entries: Vec<&str> = req.entries.iter().map(String::as_str).collect();
    let spec = match lower_module_to_spec_mir(&module, (!entries.is_empty()).then_some(entries.as_slice())) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("prove error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    let skipped: Vec<(String, String)> = skipped.into_iter().map(|(n, e)| (n, e.to_string())).collect();
    let plan = plan_solvers(req.solver, &detect_solver);
    let mut notes = plan.notes.clone();
    let cache = prove_cache(&req, Path::new(&anchor), &mut notes);
    let keys = cache_keys(&fir, &format!("{}+{}+{LEAN_CHECK_ID}", plan.solver_id(), lean_prelude_id(&lean_rt_prelude_text())));
    let known = cache.as_ref().map(|c| cache_lookup(c, &keys)).map_or_else(Default::default, |(k, n)| {
        notes.extend(n);
        k
    });
    let open_laws = fir.laws.iter().any(|l| l.sites.iter().any(|s| !known.contains_key(&format!("{}#s{}", l.name, s.id.0))));
    let harnesses = if open_laws { compile_law_harnesses_native(&module).map_err(|e| notes.push(format!("law harnesses unavailable ({e}): no pre-filter"))).ok() } else { None };
    let laws: Vec<PrefilterLaw> = harnesses.iter().flat_map(LawHarnessModule::entries).filter_map(|e| if let LawHarnessEntry::Ready(h) = e { Some(PrefilterLaw { name: h.law.clone(), params: h.params.clone() }) } else { None }).collect();
    let mut exec = harnesses.as_ref().map(JitLawExecutor::new);
    let engines: Vec<SmtEngine> = plan.engines.iter().map(|i| SmtEngine { kind: i.kind, spawner: process_spawner(i), preamble: i.kind.preamble() }).collect();
    let smt = (!engines.is_empty()).then(|| SmtConfig { engines, jobs: req.jobs, timeout: req.timeout.unwrap_or(Duration::from_secs(10)), bugs: sal_prove::smt::EncoderBugs::default() });
    let opts = ProveOptions { smt, ..ProveOptions::default() };
    let input = ProveInput { fir: &fir, skipped: &skipped, laws: &laws };
    let mut report = prove_module_cached(input, &known, exec.as_mut().map(|e| e as &mut dyn CaseExecutor), &opts);
    report.notes.extend(notes);
    let skipped_laws = lean_skipped_laws(&module, &req.entries);
    if !skipped_laws.is_empty() {
        report.notes.push(format!("skipped {} law(s) not named by --entry (not proved): {}", skipped_laws.len(), skipped_laws.join(", ")));
    }
    let mut bytes = std::collections::BTreeSet::new();
    if req.lean && prove_lean_needed(&fir, &report) {
        match lean_prove_isolated(&fir, "SalExtract.sal", req.timeout) {
            Ok(o) => {
                bytes = o.bytes;
                prove_apply_kernel(&fir, &o.theorems, &o.sites, &mut report);
                report.notes.push(format!("lean kernel proved {} theorem(s) and {} per-site goal(s) in {} ms ({} run(s))", o.theorems.len(), o.sites.len(), o.ms, o.rounds));
                if !o.unsupported.is_empty() {
                    report.notes.push(format!("lean cannot extract (left unproved): {}", o.unsupported.join(", ")));
                }
            }
            Err(e) => report.notes.push(format!("lean did not prove the module: {}", e.lines().next().map_or("", |line| line))),
        }
    }
    if let Some(c) = &cache
        && let Err(e) = cache_store(c, &keys, &report)
    {
        report.notes.push(format!("proof cache not written: {e}"));
    }
    if let Some(path) = &req.emit_facts {
        match prove_write_facts(path, &fir, &report, &bytes) {
            Ok(note) => report.notes.push(note),
            Err(e) => {
                eprintln!("{e}");
                return ExitCode::FAILURE;
            }
        }
    }
    report.micros = start.elapsed().as_micros();
    crate::output::write(format_args!("{}", if req.json { report.render_ndjson() } else { report.render_human() }));
    if report.is_ok() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
