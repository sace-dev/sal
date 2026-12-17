//! Writes a `sal build --target web` bundle: `app.wasm(.mjs)`, `chunks/<name>.wasm(.mjs)`, the
//! `shaders/<name>.wgsl` + `.glsl`, the `sal-web/` runtime ([`super::runtime`]), `web.assets` (plus `web.stylesheets` / `web.favicon`,
//! deduplicated against them), `index.html` (HTML-escaped title, description, links and
//! `<base href>`; a `web.fullscreen` edge-to-edge shell), the SPA fallbacks `_redirects` + `404.html` (a copy of `index.html`) and
//! `web-manifest.json`.
//!
//! Every input path is validated and the output directory is checked against every protected
//! input first; the bundle is then written into a staging directory and swapped into place only
//! once complete ([`super::stage`]). Writes never follow a symbolic link, and assets may not
//! overwrite generated files.

use super::WasmUnit;
use super::shaders::ShaderUnit;
use super::runtime::{copy_runtime, find_runtime};
use super::stage::{Staging, copy_file, ensure_dir, guard_out, resolve_out, write_file};
use crate::manifest::web::WebConfig;
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

const RESERVED_OUTPUTS: [&str; 9] = ["index.html", "404.html", "_redirects", "web-manifest.json", "app.wasm", "app.wasm.mjs", "sal-web", "chunks", "shaders"];
const MAX_ASSET_FILES: usize = 4096;
const MAX_ASSET_DEPTH: usize = 16;
const DEFAULT_BASE: &str = "/";
const FALLBACKS: [&str; 2] = ["_redirects", "404.html"];

/// Everything one bundle needs; `root` is the manifest directory, if any, and `protected` every
/// canonical input path the output directory may not be or contain.
pub(super) struct Bundle<'a> {
    pub(super) out: &'a Path,
    pub(super) root: Option<&'a Path>,
    pub(super) protected: &'a [PathBuf],
    pub(super) web: &'a WebConfig,
    pub(super) title: &'a str,
    pub(super) app: &'a WasmUnit,
    pub(super) chunks: &'a BTreeMap<String, WasmUnit>,
    pub(super) shaders: &'a BTreeMap<String, ShaderUnit>,
}

/// Bundle-relative (`/`-separated) `web.stylesheets` and `web.favicon` destinations.
#[derive(Default)]
struct PageLinks {
    stylesheets: Vec<String>,
    favicon: Option<String>,
}

/// What [`write_bundle`] used: the runtime label and the number of copied asset files.
pub(super) struct Summary {
    pub(super) runtime: String,
    pub(super) assets: usize,
}

fn html_escape(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 16);
    for ch in raw.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            other => out.push(other),
        }
    }
    out
}

/// The `<link rel="icon">` MIME type for a favicon path (extension checked by the manifest parser).
fn favicon_mime(rel: &str) -> &'static str {
    match Path::new(rel).extension().and_then(|e| e.to_str()).map(str::to_ascii_lowercase).as_deref() {
        Some("svg") => "image/svg+xml",
        Some("png") => "image/png",
        Some("webp") => "image/webp",
        _ => "image/x-icon",
    }
}

// @sace-calls html_escape
// @sace-calls favicon_mime
/// The page shell: `<base href>` makes every relative URL (and deep links such as `/users/42`)
/// resolve against the bundle root; the app receives absolute URLs built from `document.baseURI`.
/// `fullscreen` pins the viewport (no zoom, `viewport-fit=cover`) and tags `<body>` for
/// `apollo_gpu.css`.
fn index_html(title: &str, base: &str, description: Option<&str>, links: &PageLinks, fullscreen: bool) -> String {
    let desc = description.map(|d| format!("<meta name=\"description\" content=\"{}\">\n", html_escape(d))).unwrap_or_default();
    let icon = links.favicon.as_deref().map(|f| format!("<link rel=\"icon\" type=\"{}\" href=\"./{}\">\n", favicon_mime(f), html_escape(f))).unwrap_or_default();
    let mut sheets = String::new();
    for s in &links.stylesheets {
        sheets.push_str("<link rel=\"stylesheet\" href=\"./");
        sheets.push_str(&html_escape(s));
        sheets.push_str("\">\n");
    }
    let (viewport, body) = if fullscreen {
        ("width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover", "<body class=\"sal-gpu-fullscreen\">")
    } else {
        ("width=device-width, initial-scale=1", "<body>")
    };
    format!(
        r##"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<base href="{base}">
<meta name="viewport" content="{viewport}">
{desc}<title>{title}</title>
{icon}<link rel="stylesheet" href="./sal-web/apollo.css">
{sheets}<link rel="modulepreload" href="./sal-web/app.mjs">
<link rel="modulepreload" href="./app.wasm.mjs">
</head>
{body}
<div id="app" class="sal-root"></div>
<script type="module">
import {{ mountSalApp }} from "./sal-web/app.mjs";
mountSalApp({{
  root: "#app",
  wasmUrl: new URL("./app.wasm", document.baseURI).href,
  bridgeUrl: new URL("./app.wasm.mjs", document.baseURI).href,
  manifestUrl: new URL("./web-manifest.json", document.baseURI).href,
}}).catch((err) => console.error("[sal-web]", err));
</script>
</body>
</html>
"##,
        base = html_escape(base),
        title = html_escape(title),
    )
}

/// The bundle-relative destination of asset `raw` (only normal components; never a reserved
/// output, compared case-insensitively).
fn asset_dest(raw: &str, context: &str) -> Result<PathBuf, String> {
    let rel: PathBuf = Path::new(raw).components().filter(|c| matches!(c, Component::Normal(_))).collect();
    let first = rel.components().next().and_then(|c| c.as_os_str().to_str()).unwrap_or_default().to_ascii_lowercase();
    if RESERVED_OUTPUTS.contains(&first.as_str()) {
        return Err(format!("{context}: `{raw}` would overwrite the generated `{first}`"));
    }
    Ok(rel)
}

/// Adds every regular file under `src` (recursively, never through a symbolic link) to `out`.
fn collect_asset_tree(src: &Path, rel: &Path, out: &mut BTreeMap<PathBuf, PathBuf>) -> Result<(), String> {
    let mut pending = vec![(src.to_path_buf(), rel.to_path_buf(), 0usize)];
    while let Some((dir, dir_rel, depth)) = pending.pop() {
        for entry in fs::read_dir(&dir).map_err(|e| format!("web.assets `{}`: {e}", dir.display()))? {
            let entry = entry.map_err(|e| format!("web.assets `{}`: {e}", dir.display()))?;
            let child = entry.path();
            let name = entry.file_name();
            if name.to_str().is_none_or(|n| n.contains('\\')) {
                return Err(format!("web.assets `{}`: non-UTF-8 or `\\` file names are not allowed", child.display()));
            }
            let meta = fs::symlink_metadata(&child).map_err(|e| format!("web.assets `{}`: {e}", child.display()))?;
            if meta.is_dir() && depth < MAX_ASSET_DEPTH {
                pending.push((child, dir_rel.join(&name), depth + 1));
            } else if meta.is_file() && out.len() < MAX_ASSET_FILES {
                out.insert(dir_rel.join(&name), child);
            } else {
                return Err(format!("web.assets `{}`: symbolic links, special files, nesting deeper than {MAX_ASSET_DEPTH} and more than {MAX_ASSET_FILES} files are not allowed", child.display()));
            }
        }
    }
    Ok(())
}

// @sace-calls resolve_contained_path
// @sace-calls asset_dest
// @sace-calls collect_asset_tree
/// `bundle-relative destination -> canonical source` for every asset file, resolved inside `root`.
fn plan_assets(b: &Bundle<'_>, out_canon: &Path) -> Result<BTreeMap<PathBuf, PathBuf>, String> {
    let mut files = BTreeMap::new();
    let Some(root) = b.root else { return Ok(files) };
    for raw in &b.web.assets {
        let rel = asset_dest(raw, "web.assets")?;
        let src = crate::manifest::resolve_contained_path(root, raw, "web.assets")?;
        let meta = fs::symlink_metadata(&src).map_err(|e| format!("web.assets `{raw}`: {e}"))?;
        if meta.is_dir() {
            if out_canon.starts_with(&src) {
                return Err(format!("web.assets: `{raw}` contains the output directory `{}`", b.out.display()));
            }
            collect_asset_tree(&src, &rel, &mut files)?;
        } else if meta.is_file() {
            if files.insert(rel, src).is_some() {
                return Err(format!("web.assets: duplicate asset `{raw}`"));
            }
        } else {
            return Err(format!("web.assets: `{raw}` must be a regular file or directory"));
        }
    }
    Ok(files)
}

// @sace-calls asset_dest
// @sace-calls resolve_contained_path
/// Adds the regular file `raw` to `files` unless `web.assets` already copies it there; returns
/// its bundle-relative destination.
fn plan_link(root: &Path, raw: &str, context: &str, files: &mut BTreeMap<PathBuf, PathBuf>) -> Result<String, String> {
    let rel = asset_dest(raw, context)?;
    let src = crate::manifest::resolve_contained_path(root, raw, context)?;
    let meta = fs::symlink_metadata(&src).map_err(|e| format!("{context} `{raw}`: {e}"))?;
    if !meta.is_file() {
        return Err(format!("{context}: `{raw}` must be a regular file"));
    }
    match files.get(&rel) {
        Some(existing) if *existing != src => return Err(format!("{context}: `{raw}` collides with another asset at the same bundle path")),
        Some(_) => {}
        None => {
            files.insert(rel.clone(), src);
        }
    }
    Ok(rel.to_string_lossy().replace('\\', "/"))
}

// @sace-calls plan_link
/// Resolves `web.stylesheets` / `web.favicon` into `files` (deduplicated against `web.assets`).
fn plan_page_links(b: &Bundle<'_>, files: &mut BTreeMap<PathBuf, PathBuf>) -> Result<PageLinks, String> {
    let mut links = PageLinks::default();
    let Some(root) = b.root else { return Ok(links) };
    for raw in &b.web.stylesheets {
        links.stylesheets.push(plan_link(root, raw, "web.stylesheets", files)?);
    }
    if let Some(raw) = &b.web.favicon {
        links.favicon = Some(plan_link(root, raw, "web.favicon", files)?);
    }
    Ok(links)
}

fn unit_json(prefix: &str, name: &str, unit: &WasmUnit) -> Value {
    json!({
        "wasm": format!("{prefix}{name}.wasm"),
        "loader": format!("{prefix}{name}.wasm.mjs"),
        "wasm_bytes": unit.wasm.len(),
        "loader_bytes": unit.loader.len(),
        "entries": unit.entries,
    })
}

// @sace-calls unit_json
fn web_manifest_json(b: &Bundle<'_>, base: &str, runtime: &str, runtime_files: &[String], assets: &BTreeMap<PathBuf, PathBuf>, links: &PageLinks) -> Result<String, String> {
    let chunks: serde_json::Map<String, Value> = b.chunks.iter().map(|(name, unit)| (name.clone(), unit_json("chunks/", name, unit))).collect();
    let shaders: serde_json::Map<String, Value> = b
        .shaders
        .iter()
        .map(|(name, unit)| (name.clone(), json!({ "wgsl": format!("./shaders/{name}.wgsl"), "glsl": format!("./shaders/{name}.glsl"), "stage": unit.stage })))
        .collect();
    let asset_list: Vec<String> = assets.keys().map(|p| p.to_string_lossy().replace('\\', "/")).collect();
    let doc = json!({
        "format": 1,
        "title": b.title,
        "base": base,
        "app": unit_json("", "app", b.app),
        "chunks": chunks,
        "shaders": shaders,
        "assets": asset_list,
        "runtime": { "source": runtime, "files": runtime_files },
        "stylesheets": links.stylesheets,
        "favicon": links.favicon,
        "fallback": FALLBACKS,
    });
    serde_json::to_string_pretty(&doc).map(|s| s + "\n").map_err(|e| format!("cannot encode web-manifest.json: {e}"))
}

// @sace-calls resolve_out
// @sace-calls find_runtime
// @sace-calls plan_assets
// @sace-calls plan_page_links
// @sace-calls guard_out
// @sace-calls write_staged
// @sace-calls create
// @sace-calls path
// @sace-calls commit
/// Validates every input path and the output directory, stages the whole bundle, then swaps it
/// into `b.out`.
pub(super) fn write_bundle(b: &Bundle<'_>) -> Result<Summary, String> {
    let out = resolve_out(b.out)?;
    let runtime = find_runtime(b.root, b.web.runtime_dir.as_deref())?;
    let mut assets = plan_assets(b, &out.path)?;
    let links = plan_page_links(b, &mut assets)?;
    let mut protected = b.protected.to_vec();
    protected.extend(runtime.iter().map(|r| r.dir.clone()));
    protected.extend(assets.values().cloned());
    guard_out(&out, &protected)?;
    let label = runtime.as_ref().map_or_else(|| "embedded".to_string(), |r| r.label.clone());
    let staging = Staging::create(&out)?;
    write_staged(b, staging.path(), runtime.as_ref(), &label, &assets, &links)?;
    staging.commit(&out)?;
    Ok(Summary { runtime: label, assets: assets.len() })
}

// @sace-calls write_file
// @sace-calls ensure_dir
// @sace-calls copy_runtime
// @sace-calls copy_file
// @sace-calls index_html
// @sace-calls web_manifest_json
/// Writes every bundle file into the (fresh) staging directory `dir`.
fn write_staged(b: &Bundle<'_>, dir: &Path, runtime: Option<&super::runtime::Runtime>, label: &str, assets: &BTreeMap<PathBuf, PathBuf>, links: &PageLinks) -> Result<(), String> {
    write_file(&dir.join("app.wasm"), &b.app.wasm)?;
    write_file(&dir.join("app.wasm.mjs"), b.app.loader.as_bytes())?;
    if !b.chunks.is_empty() {
        let chunk_dir = ensure_dir(dir, Path::new("chunks"))?;
        for (name, unit) in b.chunks {
            write_file(&chunk_dir.join(format!("{name}.wasm")), &unit.wasm)?;
            write_file(&chunk_dir.join(format!("{name}.wasm.mjs")), unit.loader.as_bytes())?;
        }
    }
    if !b.shaders.is_empty() {
        let shader_dir = ensure_dir(dir, Path::new("shaders"))?;
        for (name, unit) in b.shaders {
            write_file(&shader_dir.join(format!("{name}.wgsl")), unit.wgsl.as_bytes())?;
            write_file(&shader_dir.join(format!("{name}.glsl")), unit.glsl.as_bytes())?;
        }
    }
    let runtime_files = copy_runtime(dir, runtime)?;
    for (rel, src) in assets {
        let parent = rel.parent().map_or_else(|| Ok(dir.to_path_buf()), |p| ensure_dir(dir, p))?;
        copy_file(src, &parent.join(rel.file_name().unwrap_or_default()))?;
    }
    let base = b.web.base.as_deref().unwrap_or(DEFAULT_BASE);
    let index = index_html(b.title, base, b.web.description.as_deref(), links, b.web.fullscreen);
    write_file(&dir.join("index.html"), index.as_bytes())?;
    write_file(&dir.join("404.html"), index.as_bytes())?;
    write_file(&dir.join("_redirects"), format!("{base}* {base}index.html 200\n").as_bytes())?;
    write_file(&dir.join("web-manifest.json"), web_manifest_json(b, base, label, &runtime_files, assets, links)?.as_bytes())
}
