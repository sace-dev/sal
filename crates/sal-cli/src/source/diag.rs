//! Structured symbol-span diagnostics (`--diag-format=text|json`) and local dependency
//! target-compatibility verification via per-target `sal_core::analyze_module_targets`.

use super::Loaded;
use sal_core::{ResourceFacts, TargetCompat, TargetId};
use std::collections::{BTreeMap, BTreeSet};
use std::process::ExitCode;
use std::sync::OnceLock;

/// CLI diagnostic output format (`--diag-format=text|json`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DiagFormat {
    Text,
    Json,
}

static DIAG_FORMAT: OnceLock<DiagFormat> = OnceLock::new();

/// Extracts `--diag-format=text|json` (or `--diag-format text|json`) from `args`.
pub(crate) fn take_diag_format_flag(args: &mut Vec<String>) -> Result<(), String> {
    let mut kept = Vec::with_capacity(args.len());
    let mut chosen: Option<DiagFormat> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        let raw = if let Some(val) = arg.strip_prefix("--diag-format=") {
            Some(val.to_owned())
        } else if arg == "--diag-format" {
            let next = args.get(i + 1).ok_or("`--diag-format` requires `text` or `json`")?;
            i += 1;
            Some(next.clone())
        } else {
            None
        };
        if let Some(val) = raw {
            chosen = Some(match val.as_str() {
                "text" => DiagFormat::Text,
                "json" => DiagFormat::Json,
                other => return Err(format!("unknown `--diag-format` `{other}` (expected `text` or `json`)")),
            });
        } else {
            kept.push(arg.clone());
        }
        i += 1;
    }
    *args = kept;
    if let Some(fmt) = chosen {
        let _ = DIAG_FORMAT.set(fmt);
    }
    Ok(())
}

/// Structured symbol-span diagnostic carrying `(file, line, col, symbol, message)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SymbolSpanDiagnostic {
    pub file: String,
    pub line: u32,
    pub col: u32,
    pub symbol: Option<String>,
    pub message: String,
    pub suggestion: Option<String>,
}

impl SymbolSpanDiagnostic {
    pub(crate) fn plain(file: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            file: file.into(),
            line: 0,
            col: 0,
            symbol: None,
            message: message.into(),
            suggestion: None,
        }
    }

    fn format_text(&self) -> String {
        let mut out = if self.line == 0 && self.col == 0 {
            if self.file.is_empty() {
                self.message.clone()
            } else {
                format!("{}: {}", self.file, self.message)
            }
        } else if let Some(sym) = self.symbol.as_deref().filter(|s| !s.is_empty()) {
            format!("{}:{}:{} [{sym}] {}", self.file, self.line, self.col, self.message)
        } else {
            format!("{}:{}:{} {}", self.file, self.line, self.col, self.message)
        };
        if let Some(hint) = &self.suggestion {
            out.push_str("\n  hint: ");
            out.push_str(hint);
        }
        out
    }

    fn to_json(&self) -> serde_json::Value {
        serde_json::json!({
            "file": self.file,
            "line": self.line,
            "col": self.col,
            "symbol": self.symbol,
            "message": self.message,
            "suggestion": self.suggestion,
        })
    }
}

// @sace-calls format_text
// @sace-calls to_json
fn format_diagnostics(diags: &[SymbolSpanDiagnostic], fmt: DiagFormat) -> String {
    match fmt {
        DiagFormat::Text => diags.iter().map(|d| d.format_text()).collect::<Vec<_>>().join("\n"),
        DiagFormat::Json => {
            let items: Vec<serde_json::Value> = diags.iter().map(|d| d.to_json()).collect();
            serde_json::json!({ "diagnostics": items }).to_string()
        }
    }
}

// @sace-calls format_diagnostics
/// Prints `diags` to stderr in the active `--diag-format` (`text` or `json`).
pub(crate) fn emit_diagnostics(diags: &[SymbolSpanDiagnostic]) {
    let fmt = DIAG_FORMAT.get().copied().unwrap_or(DiagFormat::Text);
    eprintln!("{}", format_diagnostics(diags, fmt));
}

pub(crate) fn dep_target_reasons(
    item: &sal_core::ast::Item,
    facts: &ResourceFacts,
    target_compat: &BTreeMap<TargetId, TargetCompat>,
    target: TargetId,
) -> Vec<String> {
    let mut reasons = BTreeSet::new();
    if let Some(TargetCompat::Incompatible(list)) = target_compat.get(&target) {
        for r in list {
            reasons.insert(r.to_string());
        }
    }
    if target == TargetId::Wasm {
        if facts.may_suspend {
            let mut named = false;
            let effects = match item {
                sal_core::ast::Item::Fn(f) => Some(&f.sig.effects),
                sal_core::ast::Item::ExternFn(sig) => Some(&sig.effects),
                _ => None,
            };
            if let Some(effs) = effects {
                for eff in ["io", "net"] {
                    if effs.effects.contains(eff) {
                        reasons.insert(format!("UsesEffect({eff})"));
                        named = true;
                    }
                }
            }
            if !named {
                reasons.insert("UsesEffect(io/net)".to_string());
            }
        }
        if facts.uses_ffi {
            if matches!(item, sal_core::ast::Item::ExternFn(_)) {
                reasons.insert("UsesExternFn".to_string());
            } else {
                reasons.insert("UsesEffect(ffi)".to_string());
            }
        }
    }
    reasons.into_iter().collect()
}

// @sace-calls dep_target_reasons
// @sace-calls emit_diagnostics
/// Checks locally derived target facts & compatibility on dependency symbols (never trusting
/// publisher claims) after resolving `target(...)` overrides per target, and rejects any
/// reachable dependency symbol incompatible with `targets`.
pub(crate) fn verify_dependency_targets(loaded: &Loaded, targets: &[TargetId], entries: &[String]) -> Result<(), ExitCode> {
    if loaded.dep_symbols.is_empty() || targets.is_empty() {
        return Ok(());
    }
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let mut diags = Vec::new();
    for &target in targets {
        let resolved = sal_core::resolve_module_for_target_cow(&loaded.module, target);
        let shaken_owned = if roots.is_empty() {
            None
        } else {
            sal_codegen::mir::retain_reachable_items(resolved.as_ref(), &roots).ok()
        };
        let active_module = shaken_owned.as_ref().unwrap_or(resolved.as_ref());
        let report = sal_core::analyze_module_targets(active_module);
        for item in &active_module.items {
            if matches!(item, sal_core::ast::Item::Test(_) | sal_core::ast::Item::Law(_) | sal_core::ast::Item::Use(_)) {
                continue;
            }
            // `check_module_native_owned` resolves namespaced declarations in place so `item.name()`
            // is already the qualified name (`dep::sym`).
            let sym_name = item.name();
            let key = (item.namespace(), sym_name.to_string());
            let Some(orig) = loaded.dep_symbols.get(&key) else { continue };
            let sym_report = match item.namespace() {
                "type" => report.types.get(sym_name),
                "test" => report.tests.get(sym_name),
                _ => report.functions.get(sym_name),
            };
            let Some(sym_report) = sym_report else { continue };
            let reasons = dep_target_reasons(item, &sym_report.facts, &sym_report.targets, target);
            if !reasons.is_empty() {
                diags.push(SymbolSpanDiagnostic {
                    file: orig.file.clone(),
                    line: orig.line,
                    col: orig.col,
                    symbol: Some(key.1.clone()),
                    message: format!(
                        "dependency `{}` symbol `{}` is incompatible with target `{}`: {}",
                        orig.dep_namespace,
                        key.1,
                        target.label(),
                        reasons.join(", ")
                    ),
                    suggestion: Some(format!(
                        "remove `{}`-incompatible capabilities from dependency `{}` or build for a compatible target",
                        target.label(),
                        orig.dep_namespace
                    )),
                });
            }
        }
    }
    if diags.is_empty() {
        Ok(())
    } else {
        emit_diagnostics(&diags);
        Err(ExitCode::FAILURE)
    }
}
