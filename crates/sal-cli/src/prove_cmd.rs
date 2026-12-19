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
use sal_codegen::emit::{LeanTheoremTarget, lean_rt_prelude_text};
use crate::flags::ArgCursor;
use crate::load_and_check;
use crate::prop_exec::JitLawExecutor;
use sal_codegen::jit::{LawHarnessModule, compile_law_harnesses_native};
use sal_codegen::mir::props::LawHarnessEntry;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{FirModule, SitePart, lower_spec_to_fir_partial};
use sal_prop::CaseExecutor;
use sal_prove::cache::hmac::hmac_load_or_create_key;
use sal_prove::cache::{FsProofCache, cache_keys, cache_lookup, cache_store, lean_prelude_id};
use sal_prove::facts_sig::sign_facts;
use sal_prove::obligation::law_site_is_obligation;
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

/// Parses `sal prove` flags (every valued flag also accepts `--flag=value`).
fn prove_flags(args: &[String]) -> Result<ProveRequest, String> {
    let jobs = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    let mut req = ProveRequest { cache_dir: None, no_cache: false, solver: SolverChoice::Auto, jobs, timeout: None, lean: false, json: false, emit_facts: None, entries: Vec::new(), input: Vec::new() };
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        if cur.take_entry(flag, inline, &mut req.entries)? {
            continue;
        }
        match flag {
            "--cache-dir" => req.cache_dir = Some(PathBuf::from(cur.value(flag, inline)?)),
            "--no-cache" if inline.is_none() => req.no_cache = true,
            "--solver" => {
                let v = cur.value(flag, inline)?;
                req.solver = SolverChoice::parse(v).ok_or_else(|| format!("unknown solver `{v}` (expected auto, rust, bitwuzla, z3, cross)"))?;
            }
            "--jobs" => req.jobs = cur.value(flag, inline)?.parse().ok().filter(|n| *n > 0).ok_or("`--jobs` needs a positive integer")?,
            "--timeout-ms" => req.timeout = Some(Duration::from_millis(cur.value(flag, inline)?.parse().map_err(|_| "`--timeout-ms` needs an integer")?)),
            "--lean" if inline.is_none() => req.lean = true,
            "--json" if inline.is_none() => req.json = true,
            "--emit-facts" => req.emit_facts = Some(PathBuf::from(cur.value(flag, inline)?)),
            other if other.starts_with('-') => {
                let shown = crate::flags::format_flag(other, inline);
                return Err(format!("unknown `sal prove` flag `{shown}`"));
            }
            path => req.input.push(path.to_owned()),
        }
    }
    if req.input.is_empty() && !crate::stdlib_resolve::active() && !crate::manifest::manifest_active() {
        return Err(PROVE_USAGE.to_string());
    }
    Ok(req)
}

/// The version of the Lean check behind cached `kernel` verdicts (part of every cache key): a
/// verdict of an older, weaker check is never replayed.
const LEAN_CHECK_ID: &str = "lean-check[kernel-env+json-span-v2+bounded-v1+loops-v4]";

/// The obligation ids a kernel-proved theorem discharges, from the structured target the
/// emitter recorded for it (see [`LeanTheoremTarget`]): never from the theorem's name.
// @sace-calls owner
// @sace-calls covers
fn prove_kernel_targets(fir: &FirModule, target: &LeanTheoremTarget) -> Vec<String> {
    let owner = target.owner();
    let sites = match target {
        LeanTheoremTarget::LawEnsures(..) => fir.law(owner).map(|l| &l.sites),
        _ => fir.function(owner).map(|f| &f.sites),
    };
    sites.into_iter().flatten().filter(|s| target.covers(s.part)).map(|s| format!("{owner}#s{}", s.id.0)).collect()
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
fn prove_apply_kernel(fir: &FirModule, targets: &std::collections::BTreeSet<LeanTheoremTarget>, sites: &std::collections::BTreeSet<(String, sal_mir::fir::SiteId)>, report: &mut ProveReport) {
    let mut ids: std::collections::BTreeSet<String> = targets.iter().flat_map(|t| prove_kernel_targets(fir, t)).collect();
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
        None => match std::env::var_os("SAL_CACHE_DIR").filter(|v| !v.is_empty()) {
            Some(dir) => PathBuf::from(dir),
            None => anchor.parent()?.join(".sal-cache"),
        },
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
// @sace-calls law_site_is_obligation
// @sace-calls lower_module_to_spec_mir_spanned
// @sace-calls fir_attach_site_spans
// @sace-calls prove_locate_notes
// @sace-calls prove_lean_at
// @sace-calls lean_diag_report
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
    let Ok(crate::source::Loaded { module, anchor, manifest, sources, .. }) = load_and_check(&req.input) else { return ExitCode::FAILURE };
    let base_entries = if req.entries.is_empty() { manifest.map_or_else(Vec::new, |m| m.manifest.entries) } else { req.entries.clone() };
    let mut effective_entries = base_entries.clone();
    if !effective_entries.is_empty() {
        let mut extra = Vec::new();
        for item in &module.items {
            let sal_core::Item::Fn(f) = item else { continue };
            let qual = sal_core::qualify_idempotent(&f.sig.namespace, &f.sig.name);
            if effective_entries.iter().any(|e| e == &qual || e == &f.sig.name) {
                for ov in &f.target_overrides {
                    extra.push(sal_core::target_override_spec_name(&qual, ov.target));
                }
            }
        }
        effective_entries.extend(extra);
    }
    let expanded = sal_core::expand_module_target_overrides_for_spec(&module);
    let verify_module = sal_prove::lower_refined_module_contracts(&expanded);
    let entries: Vec<&str> = effective_entries.iter().map(String::as_str).collect();
    let (spec, spans) = match sal_mir::spec_spans::lower_module_to_spec_mir_spanned(&verify_module, (!entries.is_empty()).then_some(entries.as_slice())) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("prove error: {e}");
            return ExitCode::FAILURE;
        }
    };
    let (mut fir, skipped) = lower_spec_to_fir_partial(&spec);
    sal_mir::fir::site_spans::fir_attach_site_spans(&spec, &spans, &mut fir);
    let skipped: Vec<(String, String)> = skipped.into_iter().map(|(n, e)| (n, e.to_string())).collect();
    let plan = plan_solvers(req.solver, &detect_solver);
    let mut notes = plan.notes.clone();
    let cache = prove_cache(&req, Path::new(&anchor), &mut notes);
    let keys = cache_keys(&fir, &format!("{}+{}+{LEAN_CHECK_ID}", plan.solver_id(), lean_prelude_id(&lean_rt_prelude_text())));
    let known = cache.as_ref().map(|c| cache_lookup(c, &keys)).map_or_else(Default::default, |(k, n)| {
        notes.extend(n);
        k
    });
    // A law's `requires` sites are its domain, never obligations (or cache entries): only an
    // open obligation site needs the JIT harnesses, and only laws in `fir` (`--entry`) are run.
    let open_laws = fir.laws.iter().any(|l| l.sites.iter().any(|s| law_site_is_obligation(s) && !known.contains_key(&format!("{}#s{}", l.name, s.id.0))));
    let harnesses = if open_laws { compile_law_harnesses_native(&verify_module).map_err(|e| notes.push(format!("law harnesses unavailable ({e}): no pre-filter"))).ok() } else { None };
    let ready = harnesses.iter().flat_map(LawHarnessModule::entries).filter_map(|e| if let LawHarnessEntry::Ready(h) = e { Some(h) } else { None });
    let laws: Vec<PrefilterLaw> = ready.filter(|h| fir.law(&h.law).is_some()).map(|h| PrefilterLaw { name: h.law.clone(), params: h.params.clone() }).collect();
    let mut exec = harnesses.as_ref().map(JitLawExecutor::new);
    let engines: Vec<SmtEngine> = plan.engines.iter().map(|i| SmtEngine { kind: i.kind, spawner: process_spawner(i), preamble: i.kind.preamble() }).collect();
    let smt = (!engines.is_empty()).then(|| SmtConfig { engines, jobs: req.jobs, timeout: req.timeout.unwrap_or(Duration::from_secs(10)), bugs: sal_prove::smt::EncoderBugs::default() });
    let opts = ProveOptions { smt, ..ProveOptions::default() };
    let input = ProveInput { fir: &fir, skipped: &skipped, laws: &laws };
    let mut report = prove_module_cached(input, &known, exec.as_mut().map(|e| e as &mut dyn CaseExecutor), &opts);
    report.notes.extend(notes);
    let skipped_laws = lean_skipped_laws(&module, &base_entries);
    if !skipped_laws.is_empty() {
        report.notes.push(format!("skipped {} law(s) not named by --entry (not proved): {}", skipped_laws.len(), skipped_laws.join(", ")));
    }
    let mut bytes = std::collections::BTreeSet::new();
    if req.lean && prove_lean_needed(&fir, &report) {
        match lean_prove_isolated(&fir, "SalExtract.sal", req.timeout) {
            Ok(o) => {
                bytes = o.bytes;
                prove_apply_kernel(&fir, &o.targets, &o.sites, &mut report);
                report.diagnostics = crate::lean_diag::lean_diag_report(&fir, &o.failures, &report, &|owner, clause| prove_lean_at(&spec, &spans, &fir, &sources, owner, clause));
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
    prove_locate_notes(&mut report, &sources);
    report.micros = start.elapsed().as_micros();
    crate::output::write(format_args!("{}", if req.json { report.render_ndjson() } else { report.render_human() }));
    if report.is_ok() { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

// @sace-calls locate
// @sace-calls prove_display_path
/// Moves every site note of `report` from the joined module's lines to its source file and
/// line, with the text of that line.
fn prove_locate_notes(report: &mut ProveReport, sources: &sal_mir::debug_map::DebugSources) {
    let mut texts: std::collections::BTreeMap<String, Option<String>> = std::collections::BTreeMap::new();
    for note in report.site_notes.values_mut().filter(|n| n.line > 0) {
        let (file, at) = sources.locate(sal_core::ast::Span::new(note.line, note.col));
        let text = texts.entry(file.to_string()).or_insert_with(|| std::fs::read_to_string(file).ok());
        note.snippet = text.as_deref().and_then(|t| t.lines().nth(usize::try_from(at.line).ok()?.checked_sub(1)?)).map(str::to_string);
        note.file = (file != "<module>").then(|| prove_display_path(file));
        (note.line, note.col) = (at.line, at.col);
    }
}

// @sace-calls clause_span
// @sace-calls locate
// @sace-calls prove_display_path
/// The SAL `file:line:col` of `clause` of `owner` (the clause, else the owner's declaration),
/// for a Lean diagnostic (see [`crate::lean_diag`]).
fn prove_lean_at(spec: &sal_mir::spec::SpecModule, spans: &sal_mir::spec_spans::SpecSpans, fir: &FirModule, sources: &sal_mir::debug_map::DebugSources, owner: &str, clause: &crate::lean_diag::LeanClause) -> Option<String> {
    use crate::lean_diag::LeanClause;
    let span = match clause {
        LeanClause::Requires(i) => spans.clause_span(spec, owner, SitePart::Requires(*i)),
        LeanClause::Ensures(i) => spans.clause_span(spec, owner, SitePart::Ensures(*i)),
        LeanClause::Sites(ids) => fir.function(owner).and_then(|f| f.sites.iter().find(|s| ids.contains(&s.id))).and_then(|s| s.span),
        _ => None,
    };
    let span = span.or_else(|| spans.clause_span(spec, owner, SitePart::Body)).or_else(|| spans.clause_span(spec, owner, SitePart::Ensures(0)))?;
    let (file, at) = sources.locate(span);
    Some(if file == "<module>" { format!("{}:{}", at.line, at.col) } else { format!("{}:{}:{}", prove_display_path(file), at.line, at.col) })
}

/// `file` relative to the working directory when it lies under it (diagnostics stay short).
fn prove_display_path(file: &str) -> String {
    let path = Path::new(file);
    let cwd = std::env::current_dir().ok();
    let rel = cwd.iter().flat_map(|d| [Some(d.clone()), d.canonicalize().ok()]).flatten().find_map(|d| path.strip_prefix(&d).ok().map(Path::to_path_buf));
    rel.map_or_else(|| file.to_string(), |r| r.display().to_string())
}
