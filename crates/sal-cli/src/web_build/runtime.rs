//! The `sal-web/` runtime of a `sal build --target web` bundle: every top-level regular `.mjs` /
//! `.css` file (`app.mjs`, `dom.mjs`, `router.mjs`, `islands.mjs`, `apollo.css`, `sal_web.mjs`, ...)
//! of `web.runtime_dir` (relative, contained in the workspace root, no symbolic links), else of
//! `<workspace_root>/packages/sal-web` (the manifest directory, or the working directory without a
//! manifest), else of an installed `<exe_dir>/../share/sal/sal-web`. A missing `app.mjs` /
//! `apollo.css` (matched case-insensitively) is replaced by a minimal embedded shell.

use super::stage::{copy_file, ensure_dir, write_file};
use crate::manifest::web::validate_relative_path;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// A directory holding one of these is a `packages/sal-web` runtime.
const RUNTIME_MARKERS: [&str; 2] = ["app.mjs", "sal_web.mjs"];

const MAX_RUNTIME_FILES: usize = 256;

/// Runtime files `index.html` references by exact (lower-case) name.
const CANONICAL_NAMES: [&str; 2] = ["app.mjs", "apollo.css"];

const EMBEDDED_APP_MJS: &str = r##"// Minimal SAL web shell embedded in `sal` (written by `sal build --target web` when the
// `packages/sal-web` runtime provides no `app.mjs`): instantiates the app and renders the
// result of its first zero-argument entry; `loadChunk(name)` lazily instantiates a chunk.
// Every URL resolves against `document.baseURI` (the bundle's `<base href>`), chunk URLs
// against the web manifest; a missing manifest only disables chunks.
const fetchOk = async (url) => {
  const res = await fetch(url, { credentials: "same-origin" });
  if (!res.ok) throw new Error(`SAL web: cannot fetch ${url} (HTTP ${res.status})`);
  return res;
};
const instantiate = async (base, wasm, bridge) => {
  const [mod, res] = await Promise.all([import(new URL(bridge, base).href), fetchOk(new URL(wasm, base))]);
  return mod.instantiateSal(new Uint8Array(await res.arrayBuffer()));
};
const loadInfo = async (url) => {
  try {
    return await (await fetchOk(url)).json();
  } catch (err) {
    console.warn("[sal-web] web manifest unavailable, lazy chunks disabled:", err);
    return {};
  }
};
export async function mountSalApp({ root = "#app", wasmUrl = "./app.wasm", bridgeUrl, manifestUrl = "./web-manifest.json" } = {}) {
  const el = typeof root === "string" ? document.querySelector(root) : root;
  const base = new URL(manifestUrl ?? "./web-manifest.json", document.baseURI);
  const wasm = new URL(wasmUrl, document.baseURI).href;
  const [info, sal] = await Promise.all([loadInfo(base), instantiate(document.baseURI, wasm, bridgeUrl ?? `${wasm}.mjs`)]);
  const chunks = info.chunks ?? {};
  const cache = new Map();
  const loadChunk = (name) => {
    if (!Object.hasOwn(chunks, name)) return Promise.reject(new Error(`SAL web: unknown chunk ${name}`));
    if (!cache.has(name)) cache.set(name, instantiate(base, chunks[name].wasm, chunks[name].loader));
    return cache.get(name);
  };
  const entry = info.app?.entries?.[0];
  const run = entry !== undefined && Object.hasOwn(sal.exports, entry) ? sal.exports[entry] : undefined;
  if (el && typeof run === "function" && run.length === 0) el.textContent = String(run());
  return { sal, info, loadChunk };
}
"##;

const EMBEDDED_APOLLO_CSS: &str = ":root { color-scheme: light dark; font-family: system-ui, -apple-system, \"Segoe UI\", sans-serif; }\n\
body { margin: 0; }\n\
.sal-root, #app { box-sizing: border-box; min-height: 100vh; padding: 1rem; }\n";

/// A runtime directory and its host-independent label for `web-manifest.json`.
pub(super) struct Runtime {
    pub(super) dir: PathBuf,
    pub(super) label: String,
}

/// Whether `dir` is a real directory holding a regular [`RUNTIME_MARKERS`] file (any letter case).
fn is_runtime_dir(dir: &Path) -> bool {
    if !fs::symlink_metadata(dir).is_ok_and(|m| m.is_dir()) {
        return false;
    }
    let Ok(entries) = fs::read_dir(dir) else { return false };
    entries.filter_map(Result::ok).any(|e| {
        let marker = e.file_name().to_str().is_some_and(|n| RUNTIME_MARKERS.iter().any(|m| m.eq_ignore_ascii_case(n)));
        marker && fs::symlink_metadata(e.path()).is_ok_and(|m| m.is_file())
    })
}

// @sace-calls validate_relative_path
// @sace-calls resolve_contained_path
// @sace-calls is_runtime_dir
// @sace-calls runtime_label
/// The runtime to copy from, if any; `root` is the manifest directory.
pub(super) fn find_runtime(root: Option<&Path>, runtime_dir: Option<&str>) -> Result<Option<Runtime>, String> {
    if let Some(raw) = runtime_dir {
        let root = root.ok_or_else(|| "`web.runtime_dir` requires a `sal.manifest.json` workspace".to_string())?;
        validate_relative_path(raw, "web.runtime_dir")?;
        let dir = crate::manifest::resolve_contained_path(root, raw, "web.runtime_dir")?;
        if !is_runtime_dir(&dir) {
            return Err(format!("`web.runtime_dir` `{raw}` must be a directory containing `app.mjs` or `sal_web.mjs`"));
        }
        return Ok(Some(Runtime { dir, label: runtime_label(raw) }));
    }
    let workspace = root.map(Path::to_path_buf).or_else(|| std::env::current_dir().ok());
    if let Some(base) = workspace
        && base.join("packages").join("sal-web").exists()
    {
        let dir = crate::manifest::resolve_contained_path(&base, "packages/sal-web", "packages/sal-web runtime")?;
        if is_runtime_dir(&dir) {
            return Ok(Some(Runtime { dir, label: "packages/sal-web".to_string() }));
        }
    }
    let installed = std::env::current_exe().ok().as_deref().and_then(Path::parent).map(|d| d.join("..").join("share").join("sal").join("sal-web"));
    Ok(installed.filter(|d| is_runtime_dir(d)).and_then(|d| d.canonicalize().ok()).map(|dir| Runtime { dir, label: "share/sal/sal-web".to_string() }))
}

/// The `web-manifest.json` label of a validated relative `runtime_dir` (never a host path).
fn runtime_label(raw: &str) -> String {
    raw.trim_start_matches("./").trim_end_matches('/').to_string()
}

/// Output name of runtime file `name`: [`CANONICAL_NAMES`] are matched case-insensitively.
fn output_name(name: &str) -> String {
    CANONICAL_NAMES.iter().find(|c| c.eq_ignore_ascii_case(name)).map_or_else(|| name.to_string(), |c| (*c).to_string())
}

// @sace-calls output_name
/// `output name -> source` for the top-level regular `.mjs` / `.css` files of runtime `dir`;
/// names that differ only in letter case are rejected.
fn runtime_files(dir: &Path) -> Result<BTreeMap<String, PathBuf>, String> {
    let mut files = BTreeMap::new();
    let mut folded = BTreeSet::new();
    for entry in fs::read_dir(dir).map_err(|e| format!("runtime `{}`: {e}", dir.display()))? {
        let path = entry.map_err(|e| format!("runtime `{}`: {e}", dir.display()))?.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else { continue };
        let runtime_ext = path.extension().is_some_and(|e| e.eq_ignore_ascii_case("mjs") || e.eq_ignore_ascii_case("css"));
        if !runtime_ext || name.starts_with('.') {
            continue;
        }
        let meta = fs::symlink_metadata(&path).map_err(|e| format!("runtime `{}`: {e}", path.display()))?;
        if !meta.is_file() {
            return Err(format!("runtime file `{name}` must be a regular file (no symbolic links or directories)"));
        }
        if files.len() >= MAX_RUNTIME_FILES {
            return Err(format!("runtime has more than {MAX_RUNTIME_FILES} .mjs / .css files"));
        }
        if !folded.insert(name.to_ascii_lowercase()) {
            return Err(format!("runtime file names must differ in more than letter case (`{name}`)"));
        }
        files.insert(output_name(name), path);
    }
    Ok(files)
}

// @sace-calls ensure_dir
// @sace-calls runtime_files
// @sace-calls copy_file
// @sace-calls write_file
/// Copies the runtime into `out/sal-web/`, filling in the embedded `app.mjs` / `apollo.css`;
/// returns the written file names.
pub(super) fn copy_runtime(out: &Path, runtime: Option<&Runtime>) -> Result<Vec<String>, String> {
    let dest = ensure_dir(out, Path::new("sal-web"))?;
    let sources = runtime.map(|r| runtime_files(&r.dir)).transpose()?.unwrap_or_default();
    for (name, src) in &sources {
        copy_file(src, &dest.join(name))?;
    }
    let mut files: Vec<String> = sources.into_keys().collect();
    for (name, text) in [("app.mjs", EMBEDDED_APP_MJS), ("apollo.css", EMBEDDED_APOLLO_CSS)] {
        if !files.iter().any(|f| f == name) {
            write_file(&dest.join(name), text.as_bytes())?;
            files.push(name.to_string());
        }
    }
    files.sort();
    Ok(files)
}
