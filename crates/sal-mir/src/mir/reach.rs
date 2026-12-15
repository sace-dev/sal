//! Namespace-aware entry reachability and bijective native symbol mangling.
//!
//! Namespaced items keep their qualified `a::b::name` inside `SAL-MIR`. For object files and C
//! drivers, [`mangle_symbol`] maps every qualified name to plain ASCII
//! `sal_ns_<len><segment>...` (for example `bank::open` -> `sal_ns_4bank4open`) while top-level
//! names stay byte-for-byte unchanged, so existing C drivers and `--entry` names keep working.
//! A top-level name that already starts with `sal_ns_` is escaped the same way, which keeps the
//! mapping bijective ([`demangle_symbol`] inverts it). `--entry` accepts either spelling.

use super::refs::{TypeRefs, block_uses_decimal};
use super::{MirDecFrame, MirError, MirModule};
use sal_core::ast::{Item, Module};
use sal_core::checker::resolve_module;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Prefix of every mangled namespaced (or escaped) native symbol.
pub const NS_PREFIX: &str = "sal_ns_";

/// Native symbol for a (possibly qualified) SAL function name.
#[must_use]
pub fn mangle_symbol(name: &str) -> String {
    if !name.contains("::") && !name.starts_with(NS_PREFIX) {
        return name.to_string();
    }
    let mut out = NS_PREFIX.to_string();
    for segment in name.split("::") {
        let _ = write!(out, "{}{segment}", segment.len());
    }
    out
}

/// Native C symbol of an `extern` (its bare name: `ffi::puts` links as `puts`).
#[must_use]
pub fn extern_symbol(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

// @sace-calls mangle_symbol
/// Inverse of [`mangle_symbol`] for mangled symbols (`None` if `symbol` is not one).
#[must_use]
pub fn demangle_symbol(symbol: &str) -> Option<String> {
    let mut rest = symbol.strip_prefix(NS_PREFIX)?;
    let mut segments = Vec::new();
    while !rest.is_empty() {
        let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
        let len: usize = rest.get(..digits)?.parse().ok()?;
        let segment = rest.get(digits..digits.checked_add(len)?)?;
        if segment.is_empty() || segment.contains("::") {
            return None;
        }
        segments.push(segment);
        rest = rest.get(digits + len..)?;
    }
    let name = segments.join("::");
    (!segments.is_empty() && mangle_symbol(&name) == symbol).then_some(name)
}

// @sace-calls demangle_symbol
/// Resolve an `--entry` spelling (qualified or mangled) against the known function names.
pub(super) fn resolve_entry<'k>(entry: &str, known: impl Fn(&str) -> Option<&'k str>) -> Option<&'k str> {
    known(entry).or_else(|| demangle_symbol(entry).and_then(|name| known(&name)))
}

/// The functions an `--entry` list exports. An entry exports every function whose qualified
/// name or native symbol ([`mangle_symbol`]) it spells, a superset of what
/// [`retain_reachable_items`] keeps for it. The LLVM backend (`internal` linkage) and certified
/// contract elision (`requires` checks) both decide "exported" through this one resolver, so
/// they cannot disagree.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct EntryExports {
    /// Exported function names (qualified `SAL-MIR` names).
    pub exported: BTreeSet<String>,
    /// Entries that name no function.
    pub unresolved: Vec<String>,
}

impl EntryExports {
    // @sace-calls mangle_symbol
    /// Resolve `entries` against the function names `names`.
    #[must_use]
    pub fn from_entries<'n>(entries: &[&str], names: impl IntoIterator<Item = &'n str>) -> Self {
        let names: Vec<&str> = names.into_iter().collect();
        let mut out = Self::default();
        for &entry in entries {
            let hits: Vec<&str> = names.iter().copied().filter(|n| *n == entry || mangle_symbol(n) == entry).collect();
            if hits.is_empty() {
                out.unresolved.push(entry.to_string());
            }
            out.exported.extend(hits.into_iter().map(str::to_string));
        }
        out
    }

    /// `true` only when `name` is provably not exported: every entry resolved and none names
    /// it (an unresolved entry makes every function count as exported, fail closed).
    #[must_use]
    pub fn fn_is_internal(&self, name: &str) -> bool {
        self.unresolved.is_empty() && !self.exported.contains(name)
    }
}

/// Return a namespace-resolved copy of `module` keeping only symbols (functions, externs,
/// units, records, choices, interfaces) transitively reachable from `entries`. Tests are never
/// entries and are dropped.
///
/// # Errors
/// Returns [`MirError::EntryNotFound`] if an entry names no function.
// @sace-calls resolve_entry
pub fn retain_reachable_items(module: &Module, entries: &[&str]) -> Result<Module, MirError> {
    use sal_core::ast::{AstChild, Expr, Stmt};
    use sal_core::{SymbolRefKind, extract_refs};
    fn collect_expr_methods(expr: &Expr, out: &mut BTreeSet<String>) {
        if let Expr::MethodCall { method, .. } = expr {
            out.insert(method.clone());
        }
        expr.visit_children(|child| match child {
            AstChild::Expr(e) => collect_expr_methods(e, out),
            AstChild::Block(stmts) => collect_block_methods(stmts, out),
        });
    }
    fn collect_block_methods(stmts: &[Stmt], out: &mut BTreeSet<String>) {
        for stmt in stmts {
            stmt.visit_children(|child| match child {
                AstChild::Expr(e) => collect_expr_methods(e, out),
                AstChild::Block(block) => collect_block_methods(block, out),
            });
        }
    }
    let module = resolve_module(module);
    let mut by_key: BTreeMap<(&str, &str), &Item> = BTreeMap::new();
    let mut variant_owner: BTreeMap<&str, &str> = BTreeMap::new();
    for item in &module.items {
        by_key.insert((item.namespace(), item.name()), item);
        if let Item::Choice(ch) = item {
            for v in &ch.variants {
                variant_owner.insert(v.name.as_str(), ch.name.as_str());
            }
        }
    }
    let mut work: Vec<(&str, &str)> = Vec::new();
    for &entry in entries {
        let known = |name: &str| {
            let (_, key) = *by_key.keys().find(|&&(ns, n)| ns == "value" && n == name)?;
            matches!(by_key.get(&("value", key)), Some(Item::Fn(_))).then_some(key)
        };
        let Some(key) = resolve_entry(entry, known) else {
            return Err(MirError::EntryNotFound(entry.to_string()));
        };
        work.push(("value", key));
    }
    let mut keep: BTreeSet<(&str, &str)> = BTreeSet::new();
    while let Some(key) = work.pop() {
        if !keep.insert(key) {
            continue;
        }
        let Some(&item) = by_key.get(&key) else {
            continue;
        };
        for r in extract_refs(item) {
            let ns = match r.kind {
                SymbolRefKind::Calls => "value",
                SymbolRefKind::TypeRef => "type",
            };
            if let Some(&(k_ns, k_name)) = by_key.keys().find(|&&(a, b)| a == ns && b == r.name) {
                work.push((k_ns, k_name));
            }
            if let Some(&owner) = variant_owner.get(r.name.as_str()) {
                work.push(("type", owner));
            }
        }
        if let Item::Fn(function) = item {
            let mut methods = BTreeSet::new();
            collect_block_methods(&function.body, &mut methods);
            for method in &methods {
                for &(k_ns, k_name) in by_key.keys() {
                    if k_ns == "value" && k_name.rsplit("::").next() == Some(method.as_str()) {
                        work.push((k_ns, k_name));
                    }
                }
            }
        }
    }
    let items = module.items.iter().filter(|item| keep.contains(&(item.namespace(), item.name()))).cloned().collect();
    Ok(Module { items })
}

// @sace-calls aggregate_closure
// @sace-calls block_uses_decimal
// @sace-calls contains_decimal
/// `--entry` tree-shaking of a lowered module whose functions are already the reachable ones
/// (`refs` saw them all): keep only the records / choices they mention, and drop every frame's
/// `Decimal128` release when nothing live touches a decimal. Without `entries`, a no-op.
pub(super) fn shake_aggregates(out: &mut MirModule, refs: &TypeRefs, entries: Option<&[&str]>) {
    if entries.is_none() {
        return;
    }
    let keep = refs.aggregate_closure(out);
    out.records.retain(|n, _| keep.contains(n));
    out.choices.retain(|n, _| keep.contains(n));
    out.scrubs.fields.retain(|n, _| keep.contains(n));
    let m = &*out;
    let live_uses_dec = m.functions.iter().any(|f| {
        m.contains_decimal(&f.ret) || f.params.iter().any(|p| m.contains_decimal(&p.ty)) || block_uses_decimal(&f.body, m)
    }) || m.externs.iter().any(|e| {
        m.contains_decimal(&e.ret) || e.params.iter().any(|p| m.contains_decimal(&p.ty)) || e.name.starts_with("sal_rt_dec_")
    });
    if !live_uses_dec {
        for f in &mut out.functions {
            f.dec_frame = MirDecFrame::Skip;
            f.keep_decimals.clear();
        }
    }
}
