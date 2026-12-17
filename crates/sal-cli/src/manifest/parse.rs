//! Strict JSON manifest schema parsing: duplicate-key rejection, canonical dependency
//! namespaces, target parsing, and strict `link_flags` syntax validation.

use super::{DepSpec, Manifest, hash};
use sal_core::TargetId;
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};

const MAX_JSON_DEPTH: usize = 64;
const ARCHIVE_OBJECT_EXTS: &[&str] = &[".a", ".o", ".so", ".dylib", ".lib"];

struct JsonKeyChecker<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> JsonKeyChecker<'a> {
    const fn new(src: &'a str) -> Self {
        Self { src, bytes: src.as_bytes(), pos: 0 }
    }

    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn scan_string_slice(&mut self) -> Result<&'a str, String> {
        let start = self.pos;
        if self.bytes.get(self.pos) != Some(&b'"') {
            return Err("expected JSON string".to_string());
        }
        self.pos += 1;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'\\' {
                self.pos += 2;
            } else if b == b'"' {
                self.pos += 1;
                return Ok(&self.src[start..self.pos]);
            } else {
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_string())
    }

    // @sace-calls skip_ws
    // @sace-calls scan_string_slice
    // @sace-calls check_object
    // @sace-calls check_array
    fn check_value(&mut self, depth: usize) -> Result<(), String> {
        if depth > MAX_JSON_DEPTH {
            return Err(format!("JSON nesting exceeds {MAX_JSON_DEPTH}"));
        }
        self.skip_ws();
        match self.bytes.get(self.pos).copied() {
            Some(b'{') => self.check_object(depth + 1),
            Some(b'[') => self.check_array(depth + 1),
            Some(b'"') => self.scan_string_slice().map(|_| ()),
            Some(_) => {
                while let Some(&b) = self.bytes.get(self.pos) {
                    if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b'}' | b']') {
                        break;
                    }
                    self.pos += 1;
                }
                Ok(())
            }
            None => Err("unexpected end of JSON".to_string()),
        }
    }

    // @sace-calls skip_ws
    // @sace-calls scan_string_slice
    // @sace-calls check_value
    fn check_object(&mut self, depth: usize) -> Result<(), String> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(());
        }
        let mut seen = BTreeSet::new();
        loop {
            self.skip_ws();
            let raw_key = self.scan_string_slice()?;
            let key: String = serde_json::from_str(raw_key).map_err(|e| format!("invalid JSON key: {e}"))?;
            if !seen.insert(key.clone()) {
                return Err(format!("duplicate JSON key `{key}`"));
            }
            self.skip_ws();
            if self.bytes.get(self.pos) != Some(&b':') {
                return Err("expected `:` after JSON object key".to_string());
            }
            self.pos += 1;
            self.check_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err("expected `,` or `}` in JSON object".to_string()),
            }
        }
    }

    // @sace-calls skip_ws
    // @sace-calls check_value
    fn check_array(&mut self, depth: usize) -> Result<(), String> {
        self.pos += 1;
        self.skip_ws();
        if self.bytes.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(());
        }
        loop {
            self.check_value(depth)?;
            self.skip_ws();
            match self.bytes.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(());
                }
                _ => return Err("expected `,` or `]` in JSON array".to_string()),
            }
        }
    }
}

// @sace-calls new
// @sace-calls check_value
fn reject_duplicate_json_keys(text: &str) -> Result<(), String> {
    let mut checker = JsonKeyChecker::new(text);
    checker.check_value(0)
}

fn parse_target_id(raw: &str) -> Result<TargetId, String> {
    match raw {
        "native" => Ok(TargetId::Native),
        "wasm" => Ok(TargetId::Wasm),
        "c" | "c11" => Ok(TargetId::C11),
        "rust" => Ok(TargetId::Rust),
        "swift" => Ok(TargetId::Swift),
        "kotlin" => Ok(TargetId::Kotlin),
        "js" => Ok(TargetId::Js),
        "wgsl" => Ok(TargetId::Wgsl),
        "st" | "plc" => Ok(TargetId::St),
        other => Err(format!("unknown manifest target `{other}` (expected: native, wasm, c, rust, swift, kotlin, js, wgsl, st)")),
    }
}

pub(super) fn parse_namespace_segments(ns: &str) -> Result<Vec<String>, String> {
    if ns.is_empty() {
        return Err("dependency namespace cannot be empty".to_string());
    }
    if ns.contains("::") && ns.contains('.') {
        return Err(format!("dependency namespace `{ns}` cannot mix `::` and `.` separators"));
    }
    let parts: Vec<&str> = if ns.contains("::") { ns.split("::").collect() } else { ns.split('.').collect() };
    let mut segments = Vec::with_capacity(parts.len());
    for part in parts {
        let valid = !part.is_empty()
            && part.bytes().next().is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_');
        if !valid {
            return Err(format!("invalid dependency namespace `{ns}`: segment `{part}` must be an ASCII identifier"));
        }
        segments.push(part.to_owned());
    }
    if segments.first().is_some_and(|s| s == sal_core::symbols::STD_NAMESPACE) {
        return Err(format!("dependency namespace `{ns}` cannot use reserved `stdlib` namespace"));
    }
    Ok(segments)
}

pub(super) fn parse_string_list(obj: &Map<String, Value>, key: &str, required: bool, origin: &str) -> Result<Vec<String>, String> {
    let Some(val) = obj.get(key) else {
        return if required { Err(format!("{origin}: manifest missing required field `{key}`")) } else { Ok(Vec::new()) };
    };
    let arr = val.as_array().ok_or_else(|| format!("{origin}: field `{key}` must be an array of strings"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (idx, item) in arr.iter().enumerate() {
        let s = item.as_str().ok_or_else(|| format!("{origin}: `{key}[{idx}]` must be a string"))?;
        if s.trim().is_empty() {
            return Err(format!("{origin}: `{key}[{idx}]` cannot be empty"));
        }
        out.push(s.to_owned());
    }
    Ok(out)
}

fn validate_link_flag_syntax(raw: &str, origin: &str) -> Result<(), String> {
    if raw.chars().any(char::is_control) {
        return Err(format!("{origin}: invalid `link_flags` entry `{raw}`: control characters are not allowed"));
    }
    if let Some(lib) = raw.strip_prefix("-l") {
        let valid_name = !lib.is_empty()
            && !lib.starts_with('-')
            && lib.chars().all(|c| c.is_ascii_alphanumeric() || "_-.+".contains(c));
        if valid_name {
            return Ok(());
        }
        return Err(format!(
            "{origin}: invalid `link_flags` library `{raw}` (expected `-l<safe_name>` or workspace-contained archive/object path)"
        ));
    }
    if raw.starts_with('-') {
        return Err(format!(
            "{origin}: disallowed linker flag `{raw}` (only `-l<safe_name>` or workspace-contained archive/object paths are allowed)"
        ));
    }
    if raw.contains('\\') || !ARCHIVE_OBJECT_EXTS.iter().any(|ext| raw.ends_with(ext)) {
        return Err(format!(
            "{origin}: invalid `link_flags` path `{raw}` (expected `-l<safe_name>` or workspace-contained archive/object path)"
        ));
    }
    Ok(())
}

// @sace-calls normalize_hex_digest
fn parse_dep_spec(ns: &str, val: &Value, origin: &str) -> Result<DepSpec, String> {
    let obj = val.as_object().ok_or_else(|| format!("{origin}: dependency `{ns}` must be a JSON object"))?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "path" | "content_key" | "sha256") {
            return Err(format!("{origin}: dependency `{ns}` has unknown field `{key}`"));
        }
    }
    let path = obj.get("path").and_then(Value::as_str).filter(|s| !s.trim().is_empty())
        .ok_or_else(|| format!("{origin}: dependency `{ns}` missing non-empty string field `path`"))?.to_owned();
    let parse_opt_digest = |field: &str| -> Result<Option<String>, String> {
        let Some(v) = obj.get(field) else { return Ok(None) };
        let raw = v.as_str().ok_or_else(|| format!("{origin}: dependency `{ns}` field `{field}` must be a string"))?;
        hash::normalize_hex_digest(raw, field).map(Some).map_err(|e| format!("{origin}: dependency `{ns}`: {e}"))
    };
    Ok(DepSpec { path, content_key: parse_opt_digest("content_key")?, sha256: parse_opt_digest("sha256")? })
}

// @sace-calls reject_duplicate_json_keys
// @sace-calls parse_string_list
// @sace-calls parse_target_id
// @sace-calls validate_link_flag_syntax
// @sace-calls parse_namespace_segments
// @sace-calls parse_dep_spec
// @sace-calls parse_web
pub(super) fn parse_manifest_str(text: &str, origin: &str) -> Result<Manifest, String> {
    let root: Value = serde_json::from_str(text).map_err(|e| format!("{origin}: invalid manifest JSON: {e}"))?;
    reject_duplicate_json_keys(text).map_err(|e| format!("{origin}: invalid manifest JSON: {e}"))?;
    let obj = root.as_object().ok_or_else(|| format!("{origin}: manifest root must be a JSON object"))?;
    for key in obj.keys() {
        if !matches!(key.as_str(), "name" | "version" | "sources" | "targets" | "entries" | "link_flags" | "dependencies" | "web") {
            return Err(format!("{origin}: unknown manifest field `{key}`"));
        }
    }
    let name = obj.get("name").and_then(Value::as_str)
        .filter(|s| !s.trim().is_empty() && !s.contains(['/', '\\', '\0', '\r', '\n']))
        .ok_or_else(|| format!("{origin}: manifest missing valid non-empty string field `name`"))?.to_owned();
    let version = match obj.get("version") {
        Some(v) => Some(v.as_str().filter(|s| !s.trim().is_empty() && !s.contains(['\0', '\r', '\n']))
            .ok_or_else(|| format!("{origin}: field `version` must be a non-empty string"))?.to_owned()),
        None => None,
    };
    let sources = parse_string_list(obj, "sources", true, origin)?;
    if sources.is_empty() {
        return Err(format!("{origin}: field `sources` must contain at least one source path"));
    }
    let mut targets = Vec::new();
    for raw in parse_string_list(obj, "targets", false, origin)? {
        let id = parse_target_id(&raw).map_err(|e| format!("{origin}: {e}"))?;
        if !targets.contains(&id) { targets.push(id); }
    }
    let entries = parse_string_list(obj, "entries", false, origin)?;
    let link_flags = parse_string_list(obj, "link_flags", false, origin)?;
    for flag in &link_flags {
        validate_link_flag_syntax(flag, origin)?;
    }
    let mut dependencies = BTreeMap::new();
    if let Some(deps_val) = obj.get("dependencies") {
        let deps_obj = deps_val.as_object().ok_or_else(|| format!("{origin}: field `dependencies` must be a JSON object"))?;
        for (ns, val) in deps_obj {
            let segments = parse_namespace_segments(ns).map_err(|e| format!("{origin}: {e}"))?;
            let canonical_ns = segments.join("::");
            if dependencies.contains_key(&canonical_ns) {
                return Err(format!("{origin}: duplicate dependency namespace `{canonical_ns}` (from `{ns}`)"));
            }
            dependencies.insert(canonical_ns, parse_dep_spec(ns, val, origin)?);
        }
    }
    let web = obj.get("web").map(|v| super::web::parse_web(v, origin)).transpose()?;
    Ok(Manifest { name, version, sources, targets, entries, link_flags, dependencies, web })
}
