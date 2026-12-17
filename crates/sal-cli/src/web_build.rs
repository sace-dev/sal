//! `sal build --target web`: a one-command static web bundle. The app (`.sal` files or a
//! `sal.manifest.json` workspace) compiles to `app.wasm` + `app.wasm.mjs`, every `web.chunks`
//! island to `chunks/<name>.wasm` + `.wasm.mjs`, every `web.shaders` entry to
//! `shaders/<name>.wgsl` + `.glsl` ([`shaders`]); [`bundle`] then copies the `packages/sal-web`
//! runtime (or writes a minimal embedded shell) and `web.assets`, and emits `index.html`,
//! `404.html`, `_redirects` and `web-manifest.json`.
//!
//! Without `--entry` or manifest `entries`, an app defining `salAppInit` / `salAppEvent` is
//! tree-shaken to those hooks (so `--stdlib` drops native-only modules such as `stdlib::crypto`).
//! Every chunk compiles in the app's context (manifest dependencies, `--stdlib`, app sources plus
//! its own file) and is tree-shaken to its `entries` (default: the functions of its own file).
//!
//! Fail-closed: every compiled symbol must be WebAssembly-compatible (no `effects [io, net]`, no
//! extern / `sal_std_*` FFI), every chunk / asset / runtime path must stay inside the workspace
//! root, the output directory may not be or contain an input, `--proofs` verifies signed facts
//! fail-closed, and the bundle is staged and only swapped into place once complete ([`stage`]).

mod bundle;
mod runtime;
mod shaders;
mod stage;

use crate::flags::{ArgCursor, format_flag, require_inputs};
use crate::manifest::web::WebChunk;
use crate::source::Loaded;
use sal_codegen::{MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WasmBuildOptions};
use sal_core::{Module, TargetId};
use sal_mir::facts::ProvedFacts;
use sal_prove::cache::hmac::hmac_load_key;
use sal_prove::facts_sig::verify_signed_facts;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

/// App lifecycle hooks used as default tree-shaking roots.
const APP_HOOKS: [&str; 2] = ["salAppInit", "salAppEvent"];

const WEB_USAGE: &str =
    "usage: sal build --target web [--entry <fn>]... [--wasm-memory-pages <1..=1024>] [--proofs <facts>] [--elide=certified|smt] [--manifest <sal.manifest.json>] [--stdlib[=<dir>]] [<path>...] -o <out_dir>";

struct WebRequest {
    input: Vec<String>,
    out: PathBuf,
    entries: Vec<String>,
    memory_pages: Option<u32>,
    release: bool,
    size: bool,
    proofs: Option<String>,
    elide_smt: bool,
}

/// Shared compile flags forwarded to every WASM unit (`app` and each lazy chunk).
struct UnitProfile<'a> {
    release: bool,
    opt_size: bool,
    facts: Option<&'a ProvedFacts>,
    elide_smt: bool,
}

/// One compiled WebAssembly module and its ES2022 loader.
pub(crate) struct WasmUnit {
    pub(crate) wasm: Vec<u8>,
    pub(crate) loader: String,
    pub(crate) entries: Vec<String>,
}

/// Whether the last `--target` of the `sal build` arguments `args` is `web`.
pub(crate) fn wants_web(args: &[String]) -> bool {
    let mut cur = ArgCursor::new(args);
    let mut web = false;
    while let Some((flag, inline)) = cur.next_arg() {
        if flag == "--target" {
            web = cur.value(flag, inline).is_ok_and(|v| v == "web");
        }
    }
    web
}

fn parse_pages(val: &str) -> Result<u32, String> {
    val.parse::<u32>()
        .ok()
        .filter(|p| (MIN_WASM_MEMORY_PAGES..=MAX_WASM_MEMORY_PAGES).contains(p))
        .ok_or_else(|| format!("`--wasm-memory-pages` must be an integer in `{MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}`, got `{val}`"))
}

// @sace-calls parse_pages
// @sace-calls take_entry
// @sace-calls format_flag
fn parse_web_flags(args: &[String]) -> Result<WebRequest, String> {
    let mut req = WebRequest { input: Vec::new(), out: PathBuf::new(), entries: Vec::new(), memory_pages: None, release: false, size: false, proofs: None, elide_smt: false };
    let mut out = None;
    let mut cur = ArgCursor::new(args);
    while let Some((flag, inline)) = cur.next_arg() {
        if cur.take_entry(flag, inline, &mut req.entries)? {
            continue;
        }
        match flag {
            "--target" => {
                cur.value(flag, inline)?;
            }
            "--wasm-memory-pages" => req.memory_pages = Some(parse_pages(cur.value(flag, inline)?)?),
            "-o" | "--out" => out = Some(PathBuf::from(cur.value(flag, inline)?)),
            "--release" if inline.is_none() => req.release = true,
            "--size" if inline.is_none() => {
                req.release = true;
                req.size = true;
            }
            "--proofs" => {
                let val = cur.value(flag, inline).map_err(|_| "`--proofs` requires a facts file (`sal prove --emit-facts`)".to_owned())?;
                req.proofs = Some(val.to_owned());
            }
            "--elide" if matches!(inline, Some("smt" | "certified")) => req.elide_smt = inline == Some("smt"),
            "--link" => return Err("`--link` applies to `--target native` objects".to_string()),
            other if other.starts_with('-') => {
                return Err(format!("unknown option `{}` for `sal build --target web`", format_flag(other, inline)));
            }
            path => req.input.push(path.to_owned()),
        }
    }
    req.out = out.ok_or_else(|| format!("missing output directory `-o <out_dir>`\n{WEB_USAGE}"))?;
    Ok(req)
}

// @sace-calls hmac_load_key
// @sace-calls verify_signed_facts
/// Reads and verifies signed `--proofs` facts fail-closed (tampered/unsigned facts elide nothing).
fn load_web_proofs(path: Option<&str>) -> Result<Option<ProvedFacts>, String> {
    let Some(path) = path else { return Ok(None) };
    let text = fs::read_to_string(path).map_err(|e| format!("reading proofs `{path}`: {e}"))?;
    let verified = hmac_load_key().map_err(|e| format!("no key to verify it: {e}")).and_then(|key| verify_signed_facts(&text, &key));
    match verified {
        Ok(facts) => Ok(Some(facts)),
        Err(e) => {
            eprintln!("warning: proofs `{path}` failed facts signature verification ({e}): no contract check elided");
            crate::output::line!("  proved contract checks elided: none (facts signature verification failed)");
            crate::output::line!("  proved body checks elided: none (facts signature verification failed)");
            Ok(None)
        }
    }
}

// @sace-calls analyze_module_targets
// @sace-calls dep_target_reasons
/// `symbol: reasons` for every symbol of `module` that cannot run on WebAssembly.
fn wasm_incompatibilities(module: &Module) -> Vec<String> {
    let report = sal_core::analyze_module_targets(module);
    let mut out = Vec::new();
    for item in &module.items {
        if matches!(item, sal_core::ast::Item::Test(_) | sal_core::ast::Item::Law(_) | sal_core::ast::Item::Use(_)) {
            continue;
        }
        let name = item.name();
        let sym = match item.namespace() {
            "type" => report.types.get(name),
            "test" => report.tests.get(name),
            _ => report.functions.get(name),
        };
        let Some(sym) = sym else { continue };
        let reasons = crate::source::dep_target_reasons(item, &sym.facts, &sym.targets, TargetId::Wasm);
        if !reasons.is_empty() {
            out.push(format!("`{name}`: {}", reasons.join(", ")));
        }
    }
    out
}

// @sace-calls retain_reachable_items
// @sace-calls wasm_incompatibilities
// @sace-calls proved_report
// @sace-calls compile_module_wasm_with_options
// @sace-calls compile_module_wasm_for_entries_with_options
/// Resolves `module` for WebAssembly, tree-shakes it to `entries`, rejects any symbol that is
/// not WebAssembly-compatible, and compiles it (with verified `--proofs` elision when supplied).
fn compile_unit(module: &Module, entries: &[String], pages: Option<u32>, prof: &UnitProfile<'_>, label: &str) -> Result<WasmUnit, String> {
    let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::Wasm);
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let shaken = if roots.is_empty() {
        None
    } else {
        Some(sal_codegen::mir::retain_reachable_items(resolved.as_ref(), &roots).map_err(|e| format!("{label}: {e}"))?)
    };
    let target = shaken.as_ref().unwrap_or(resolved.as_ref());
    let bad = wasm_incompatibilities(target);
    if !bad.is_empty() {
        return Err(format!("{label} is not WebAssembly-compatible (`--target web` is fail-closed):\n  {}", bad.join("\n  ")));
    }
    if let Some(facts) = prof.facts {
        let entry_opt = (!roots.is_empty()).then_some(roots.as_slice());
        let (report, body) = sal_codegen::wasm::proofs::proved_report(target, facts, entry_opt, prof.elide_smt).unwrap_or_default();
        for n in &report.notes {
            eprintln!("note: {n}");
        }
        crate::output::line!(
            "  [{label}] proved contract checks elided: {}",
            if report.elided.is_empty() { "none".to_string() } else { report.elided.join(", ") }
        );
        crate::output::line!("  [{label}] proved body checks elided: {}", if body.is_empty() { "none".to_string() } else { body.join(", ") });
    }
    let opts = WasmBuildOptions {
        initial_memory_pages: pages,
        opt_size: prof.opt_size,
        release: prof.release,
        proved_facts: prof.facts.cloned(),
        elide_smt: prof.elide_smt,
    };
    let built = if roots.is_empty() {
        sal_codegen::compile_module_wasm_with_options(target, opts)
    } else {
        sal_codegen::wasm::compile_module_wasm_for_entries_with_options(target, Some(roots.as_slice()), opts)
    };
    let artifact = built.map_err(|e| format!("{label}: WASM codegen error: {e}"))?;
    Ok(WasmUnit { wasm: artifact.bytes, loader: artifact.js_loader, entries: entries.to_vec() })
}

/// The functions of `module` named `salAppInit` / `salAppEvent` (unqualified or `...::<hook>`).
fn app_hook_entries(module: &Module) -> Vec<String> {
    let is_hook = |name: &str| APP_HOOKS.iter().any(|h| name.strip_suffix(h).is_some_and(|p| p.is_empty() || p.ends_with("::")));
    module
        .items
        .iter()
        .filter(|item| matches!(item, sal_core::ast::Item::Fn(_)) && is_hook(item.name()))
        .map(|item| item.name().to_owned())
        .collect()
}

/// A web chunk resolved against the app context: its canonical source, its own module when the
/// source is not part of the app (`None`: reuse the app module) and its tree-shaking roots.
struct ChunkPlan {
    path: PathBuf,
    module: Option<Module>,
    entries: Vec<String>,
}

// @sace-calls resolve_contained_path
// @sace-calls read_source_file
// @sace-calls strip_bom
// @sace-calls parse_module
// @sace-calls load_projection
/// Compiles web chunk `name` in the app context (`inputs` re-loaded with the chunk's own file
/// unless `loaded` already contains it); without `entries`, roots are its own functions.
fn load_chunk(inputs: &[String], loaded: &Loaded, root: &Path, name: &str, chunk: &WebChunk) -> Result<ChunkPlan, String> {
    let ctx = format!("web chunk `{name}`");
    let file = &chunk.source;
    let path = crate::manifest::resolve_contained_path(root, file, &format!("{ctx}: source"))?;
    let text = crate::source::read_source_file(&path).map_err(|e| format!("{ctx}: `{file}`: {e}"))?;
    let parsed = sal_core::parse_module(sal_core::lexer::strip_bom(&text))
        .map_err(|e| format!("{ctx}: {file}:{}:{}: parse error: {}", e.line, e.col, e.message))?;
    let entries = if chunk.entries.is_empty() {
        parsed.items.iter().filter(|i| matches!(i, sal_core::ast::Item::Fn(_))).map(sal_core::ast::Item::qualified_name).collect()
    } else {
        chunk.entries.clone()
    };
    if entries.is_empty() {
        return Err(format!("{ctx}: `{file}` declares no functions"));
    }
    let path_str = path.to_str().ok_or_else(|| format!("{ctx}: non-UTF-8 source path `{}`", path.display()))?;
    if loaded.sources.starts.values().any(|f| f == path_str) {
        return Ok(ChunkPlan { path, module: None, entries });
    }
    let mut chunk_inputs = inputs.to_vec();
    chunk_inputs.push(path_str.to_owned());
    let module = crate::source::load_projection(&chunk_inputs).map_err(|_| format!("{ctx}: `{file}` does not compile in the app context (see the diagnostics above)"))?.module;
    Ok(ChunkPlan { path, module: Some(module), entries })
}

/// Default page title: the first input's file stem, else `SAL app`.
fn default_title(inputs: &[String]) -> String {
    inputs
        .first()
        .and_then(|i| Path::new(i).file_stem())
        .and_then(|s| s.to_str())
        .filter(|s| !s.is_empty())
        .map_or_else(|| "SAL app".to_string(), str::to_owned)
}

// @sace-calls parse_web_flags
// @sace-calls require_inputs
// @sace-calls load_and_check
// @sace-calls app_hook_entries
// @sace-calls verify_dependency_targets
// @sace-calls load_web_proofs
// @sace-calls compile_unit
// @sace-calls load_chunk
// @sace-calls default_title
// @sace-calls compile_shaders
// @sace-calls write_bundle
fn build_web(args: &[String]) -> Result<(), String> {
    let mut req = parse_web_flags(args)?;
    require_inputs(&req.input, Some(&format!("error: missing input `<path>...` or `--manifest`\n{WEB_USAGE}"))).map_err(|_| String::new())?;
    let loaded = crate::load_and_check(&req.input).map_err(|_| String::new())?;
    let manifest = loaded.manifest.as_ref();
    if req.entries.is_empty()
        && let Some(rm) = manifest
    {
        req.entries.clone_from(&rm.manifest.entries);
    }
    if req.entries.is_empty() {
        req.entries = app_hook_entries(&loaded.module);
    }
    crate::source::verify_dependency_targets(&loaded, &[TargetId::Wasm], &req.entries).map_err(|_| String::new())?;
    let facts = load_web_proofs(req.proofs.as_deref())?;
    let prof = UnitProfile { release: req.release, opt_size: req.size, facts: facts.as_ref(), elide_smt: req.elide_smt };
    let app = compile_unit(&loaded.module, &req.entries, req.memory_pages, &prof, "app")?;
    let web = manifest.and_then(|rm| rm.manifest.web.clone()).unwrap_or_default();
    let mut protected: Vec<PathBuf> = loaded.sources.starts.values().map(PathBuf::from).collect();
    protected.extend(req.input.iter().filter_map(|i| Path::new(i).canonicalize().ok()));
    let mut chunks = BTreeMap::new();
    let mut shaders = BTreeMap::new();
    if let Some(rm) = manifest {
        protected.push(rm.root_dir.clone());
        shaders = shaders::compile_shaders(&rm.root_dir, &web.shaders, &mut protected)?;
        for (name, chunk) in &web.chunks {
            let plan = load_chunk(&req.input, &loaded, &rm.root_dir, name, chunk)?;
            let module = plan.module.as_ref().unwrap_or(&loaded.module);
            chunks.insert(name.clone(), compile_unit(module, &plan.entries, chunk.memory_pages, &prof, &format!("web chunk `{name}`"))?);
            protected.push(plan.path);
        }
    }
    let title = web.title.clone().or_else(|| manifest.map(|rm| rm.manifest.name.clone())).unwrap_or_else(|| default_title(&req.input));
    let plan = bundle::Bundle { out: &req.out, root: manifest.map(|rm| rm.root_dir.as_path()), protected: &protected, web: &web, title: &title, app: &app, chunks: &chunks, shaders: &shaders };
    let summary = bundle::write_bundle(&plan)?;
    crate::output::line!(
        "Built web bundle in {}: app.wasm ({} B) + {} lazy chunk(s) + {} shader(s)\n  [runtime: {} | assets: {} file(s) | check: {} µs]",
        req.out.display(),
        app.wasm.len(),
        chunks.len(),
        shaders.len(),
        summary.runtime,
        summary.assets,
        loaded.check_us
    );
    Ok(())
}

// @sace-calls build_web
/// Execute `sal build --target web [--entry <fn>]... [--wasm-memory-pages <n>] [<path>...] -o <out_dir>`.
pub(crate) fn cmd_build_web(args: &[String]) -> ExitCode {
    match build_web(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("error: {e}");
            }
            ExitCode::FAILURE
        }
    }
}
