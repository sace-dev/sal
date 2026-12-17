//! Optional `web` section of `sal.manifest.json` for `sal build --target web`: the page title,
//! the `<base href>` the bundle is served under, lazily loaded WebAssembly chunks (islands), static
//! assets, page stylesheets / favicon / description, a `packages/sal-web` runtime override, pure-SAL
//! GPU `shaders` and the `fullscreen` page shell. Every chunk / shader / asset path is checked lexically here (relative, no `..`, no `\`, no
//! control characters); `sal build --target web` resolves it again against the canonical
//! workspace root, rejecting symbolic links.

use sal_codegen::emit::GpuStage;
use sal_codegen::{MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path};

const MAX_TITLE_CHARS: usize = 256;
const MAX_CHUNK_NAME_BYTES: usize = 64;
const MAX_SHADER_NAME_BYTES: usize = 64;
const MAX_BASE_CHARS: usize = 256;
const MAX_DESCRIPTION_CHARS: usize = 320;
const STYLESHEET_EXTENSIONS: [&str; 1] = ["css"];
const FAVICON_EXTENSIONS: [&str; 4] = ["svg", "png", "ico", "webp"];

/// The `web` manifest object (every field optional).
#[derive(Debug, Clone, Default)]
pub(crate) struct WebConfig {
    /// Page `<title>` (default: the manifest `name`).
    pub title: Option<String>,
    /// `<base href>` path the bundle is served under (`/...`/), default `/`.
    pub base: Option<String>,
    /// `chunk_name -> chunk`, compiled to `chunks/<name>.wasm` + `.wasm.mjs`.
    pub chunks: BTreeMap<String, WebChunk>,
    /// Workspace-relative files / directories copied into the output directory.
    pub assets: Vec<String>,
    /// Override for the `packages/sal-web` runtime directory (relative to the manifest).
    pub runtime_dir: Option<String>,
    /// Workspace-relative `.css` files linked from `index.html` after the runtime stylesheet.
    pub stylesheets: Vec<String>,
    /// Workspace-relative `.svg` / `.png` / `.ico` / `.webp` page icon.
    pub favicon: Option<String>,
    /// `<meta name="description">` text.
    pub description: Option<String>,
    /// `shader_name -> shader`, compiled to `shaders/<name>.wgsl` + `shaders/<name>.glsl`.
    pub shaders: BTreeMap<String, WebShader>,
    /// Edge-to-edge page shell for a full-screen `sal-gpu` app (no zoom, `viewport-fit=cover`).
    pub fullscreen: bool,
}

/// One pure-SAL GPU shader for the `sal-gpu` island.
#[derive(Debug, Clone)]
pub(crate) struct WebShader {
    /// Workspace-relative `.sal` source file.
    pub entry: String,
    /// Stage wrapper: `fragment` (default), `points` or `library`.
    pub stage: GpuStage,
}

/// One lazily loaded WebAssembly chunk.
#[derive(Debug, Clone)]
pub(crate) struct WebChunk {
    /// Workspace-relative `.sal` source file.
    pub source: String,
    /// Tree-shaking roots (empty: every function).
    pub entries: Vec<String>,
    /// Initial linear-memory pages.
    pub memory_pages: Option<u32>,
}

/// Rejects empty, absolute, `..`, `\`, NUL / control-character paths and paths naming no file.
pub(crate) fn validate_relative_path(raw: &str, context: &str) -> Result<(), String> {
    if raw.trim().is_empty() || raw.contains('\\') || raw.chars().any(char::is_control) {
        return Err(format!("{context}: invalid path `{raw}`"));
    }
    let path = Path::new(raw);
    if path.is_absolute() {
        return Err(format!("{context}: path `{raw}` escapes workspace root (absolute paths are not allowed)"));
    }
    let mut named = false;
    for comp in path.components() {
        match comp {
            Component::Normal(_) => named = true,
            Component::CurDir => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => {
                return Err(format!("{context}: path traversal `{raw}` outside workspace root is not allowed"));
            }
        }
    }
    if named { Ok(()) } else { Err(format!("{context}: path `{raw}` must name a file or directory inside the workspace root")) }
}

// @sace-calls validate_relative_path
/// A relative path that is also emitted as a `<link href>`: [`validate_relative_path`], no
/// whitespace, quotes, `<`, `>`, `#`, `?` or `%`, and one of the `allowed` extensions (any case).
fn validate_link_path(raw: &str, context: &str, allowed: &[&str]) -> Result<(), String> {
    validate_relative_path(raw, context)?;
    if raw.chars().any(|c| c.is_whitespace() || matches!(c, '"' | '\'' | '`' | '<' | '>' | '#' | '?' | '%')) {
        return Err(format!("{context}: path `{raw}` may not contain whitespace, quotes, `<`, `>`, `#`, `?` or `%`"));
    }
    let ext = Path::new(raw).extension().and_then(|e| e.to_str()).map(str::to_ascii_lowercase);
    if ext.as_deref().is_none_or(|e| !allowed.contains(&e)) {
        return Err(format!("{context}: `{raw}` must have one of the extensions .{}", allowed.join(", .")));
    }
    Ok(())
}

// @sace-calls parse_string_list
// @sace-calls validate_link_path
/// `web.stylesheets`: distinct (case-insensitively, after dropping `.` components) `.css` paths.
fn parse_stylesheets(obj: &Map<String, Value>, origin: &str) -> Result<Vec<String>, String> {
    let list = super::parse::parse_string_list(obj, "stylesheets", false, &format!("{origin}: web"))?;
    let ctx = format!("{origin}: web.stylesheets");
    let mut seen = BTreeSet::new();
    for raw in &list {
        validate_link_path(raw, &ctx, &STYLESHEET_EXTENSIONS)?;
        let key: Vec<String> = Path::new(raw).components().filter_map(|c| c.as_os_str().to_str()).filter(|s| *s != ".").map(str::to_ascii_lowercase).collect();
        if !seen.insert(key) {
            return Err(format!("{ctx}: duplicate stylesheet `{raw}`"));
        }
    }
    Ok(list)
}

// @sace-calls validate_link_path
/// `web.favicon`: one `.svg` / `.png` / `.ico` / `.webp` path.
fn parse_favicon(val: Option<&Value>, origin: &str) -> Result<Option<String>, String> {
    let Some(v) = val else { return Ok(None) };
    let ctx = format!("{origin}: web.favicon");
    let raw = v.as_str().ok_or_else(|| format!("{ctx} must be a path string"))?;
    validate_link_path(raw, &ctx, &FAVICON_EXTENSIONS)?;
    Ok(Some(raw.to_owned()))
}

/// `web.description`: a non-empty string of at most [`MAX_DESCRIPTION_CHARS`] characters.
fn parse_description(val: Option<&Value>, origin: &str) -> Result<Option<String>, String> {
    let Some(v) = val else { return Ok(None) };
    v.as_str()
        .filter(|s| !s.trim().is_empty() && s.chars().count() <= MAX_DESCRIPTION_CHARS && !s.chars().any(char::is_control))
        .map(|s| Some(s.to_owned()))
        .ok_or_else(|| format!("{origin}: `web.description` must be a non-empty string of at most {MAX_DESCRIPTION_CHARS} characters without control characters"))
}

/// A same-origin absolute path prefix: starts and ends with `/`, no `//` prefix (another origin),
/// whitespace, control characters, `\`, quotes or `<` / `>`.
fn valid_base(raw: &str) -> bool {
    raw.starts_with('/')
        && raw.ends_with('/')
        && !raw.starts_with("//")
        && raw.chars().count() <= MAX_BASE_CHARS
        && !raw.chars().any(|c| c.is_control() || c.is_whitespace() || matches!(c, '"' | '\'' | '`' | '<' | '>' | '\\'))
}

// @sace-calls valid_base
fn parse_base(val: Option<&Value>, origin: &str) -> Result<Option<String>, String> {
    let Some(v) = val else { return Ok(None) };
    v.as_str().filter(|s| valid_base(s)).map(|s| Some(s.to_owned())).ok_or_else(|| {
        format!("{origin}: `web.base` must be a path starting and ending with `/` (at most {MAX_BASE_CHARS} characters; no `//` prefix, whitespace, control characters, quotes, `<`, `>` or `\\`)")
    })
}

fn valid_chunk_name(name: &str) -> bool {
    !name.is_empty() && name.len() <= MAX_CHUNK_NAME_BYTES && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

/// `[a-z0-9_-]{1,64}`: the shader is fetched as `./shaders/<name>.wgsl` / `.glsl`.
fn valid_shader_name(name: &str) -> bool {
    !name.is_empty() && name.len() <= MAX_SHADER_NAME_BYTES && name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}

// @sace-calls valid_shader_name
// @sace-calls validate_relative_path
/// `web.shaders.<name>`: `{ "entry": "<file>.sal", "stage": "fragment" | "points" | "library" }`.
fn parse_shader(name: &str, val: &Value, origin: &str) -> Result<WebShader, String> {
    if !valid_shader_name(name) {
        return Err(format!("{origin}: invalid web shader name `{}` (expected 1..={MAX_SHADER_NAME_BYTES} lowercase ASCII letters, digits, `_` or `-`)", name.escape_debug()));
    }
    let ctx = format!("{origin}: web.shaders.{name}");
    let obj = val.as_object().ok_or_else(|| format!("{ctx} must be a JSON object"))?;
    if let Some(key) = obj.keys().find(|k| !matches!(k.as_str(), "entry" | "stage")) {
        return Err(format!("{ctx} has unknown field `{key}`"));
    }
    let entry = obj.get("entry").and_then(Value::as_str).ok_or_else(|| format!("{ctx} missing string field `entry`"))?.to_owned();
    validate_relative_path(&entry, &format!("{ctx}.entry"))?;
    if Path::new(&entry).extension().is_none_or(|ext| ext != "sal") {
        return Err(format!("{ctx}.entry `{entry}` must be a .sal file"));
    }
    let stage = match obj.get("stage") {
        None => GpuStage::Fragment,
        Some(v) => v.as_str().and_then(GpuStage::parse).ok_or_else(|| format!("{ctx}.stage must be one of \"fragment\", \"points\", \"library\""))?,
    };
    Ok(WebShader { entry, stage })
}

// @sace-calls validate_relative_path
// @sace-calls valid_chunk_name
// @sace-calls parse_string_list
fn parse_chunk(name: &str, val: &Value, origin: &str) -> Result<WebChunk, String> {
    if !valid_chunk_name(name) {
        return Err(format!("{origin}: invalid web chunk name `{name}` (expected 1..={MAX_CHUNK_NAME_BYTES} ASCII letters, digits, `_` or `-`)"));
    }
    let ctx = format!("{origin}: web.chunks.{name}");
    let obj = val.as_object().ok_or_else(|| format!("{ctx} must be a JSON object"))?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "source" | "entries" | "memory_pages") {
            return Err(format!("{ctx} has unknown field `{key}`"));
        }
    }
    let source = obj.get("source").and_then(Value::as_str).ok_or_else(|| format!("{ctx} missing string field `source`"))?.to_owned();
    validate_relative_path(&source, &format!("{ctx}.source"))?;
    if Path::new(&source).extension().is_none_or(|ext| ext != "sal") {
        return Err(format!("{ctx}.source `{source}` must be a .sal file"));
    }
    let entries = super::parse::parse_string_list(obj, "entries", false, &ctx)?;
    let memory_pages = match obj.get("memory_pages") {
        None => None,
        Some(v) => Some(
            v.as_u64()
                .and_then(|n| u32::try_from(n).ok())
                .filter(|n| (MIN_WASM_MEMORY_PAGES..=MAX_WASM_MEMORY_PAGES).contains(n))
                .ok_or_else(|| format!("{ctx}.memory_pages must be an integer in `{MIN_WASM_MEMORY_PAGES}..={MAX_WASM_MEMORY_PAGES}`"))?,
        ),
    };
    Ok(WebChunk { source, entries, memory_pages })
}

// @sace-calls parse_chunk
// @sace-calls parse_base
// @sace-calls validate_relative_path
// @sace-calls parse_string_list
// @sace-calls parse_stylesheets
// @sace-calls parse_favicon
// @sace-calls parse_description
// @sace-calls parse_shader
/// Parses the optional `web` manifest object.
pub(super) fn parse_web(val: &Value, origin: &str) -> Result<WebConfig, String> {
    let obj = val.as_object().ok_or_else(|| format!("{origin}: field `web` must be a JSON object"))?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "title" | "base" | "chunks" | "assets" | "runtime_dir" | "stylesheets" | "favicon" | "description" | "shaders" | "fullscreen") {
            return Err(format!("{origin}: unknown `web` field `{key}`"));
        }
    }
    let title = match obj.get("title") {
        None => None,
        Some(v) => Some(
            v.as_str()
                .filter(|s| !s.trim().is_empty() && s.chars().count() <= MAX_TITLE_CHARS && !s.chars().any(char::is_control))
                .ok_or_else(|| format!("{origin}: `web.title` must be a non-empty string of at most {MAX_TITLE_CHARS} characters without control characters"))?
                .to_owned(),
        ),
    };
    let base = parse_base(obj.get("base"), origin)?;
    let mut chunks = BTreeMap::new();
    if let Some(chunks_val) = obj.get("chunks") {
        let chunks_obj = chunks_val.as_object().ok_or_else(|| format!("{origin}: `web.chunks` must be a JSON object"))?;
        let mut folded = BTreeSet::new();
        for (name, chunk) in chunks_obj {
            if !folded.insert(name.to_ascii_lowercase()) {
                return Err(format!("{origin}: web chunk names must differ in more than letter case (`{name}` collides on case-insensitive file systems)"));
            }
            chunks.insert(name.clone(), parse_chunk(name, chunk, origin)?);
        }
    }
    let assets = super::parse::parse_string_list(obj, "assets", false, &format!("{origin}: web"))?;
    for raw in &assets {
        validate_relative_path(raw, &format!("{origin}: web.assets"))?;
    }
    let runtime_dir = match obj.get("runtime_dir") {
        None => None,
        Some(v) => Some(
            v.as_str()
                .filter(|s| !s.trim().is_empty() && !s.contains('\\') && !s.chars().any(char::is_control))
                .ok_or_else(|| format!("{origin}: `web.runtime_dir` must be a non-empty path string"))?
                .to_owned(),
        ),
    };
    if let Some(raw) = &runtime_dir {
        validate_relative_path(raw, &format!("{origin}: web.runtime_dir"))?;
    }
    let stylesheets = parse_stylesheets(obj, origin)?;
    let favicon = parse_favicon(obj.get("favicon"), origin)?;
    let description = parse_description(obj.get("description"), origin)?;
    let mut shaders = BTreeMap::new();
    if let Some(v) = obj.get("shaders") {
        for (name, shader) in v.as_object().ok_or_else(|| format!("{origin}: `web.shaders` must be a JSON object"))? {
            shaders.insert(name.clone(), parse_shader(name, shader, origin)?);
        }
    }
    let fullscreen = match obj.get("fullscreen") {
        None => false,
        Some(v) => v.as_bool().ok_or_else(|| format!("{origin}: `web.fullscreen` must be `true` or `false`"))?,
    };
    Ok(WebConfig { title, base, chunks, assets, runtime_dir, stylesheets, favicon, description, shaders, fullscreen })
}
