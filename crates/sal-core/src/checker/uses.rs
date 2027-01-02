//! File-scoped resolution of first-class `Item::Use(UseDecl)` namespace shorthands:
//! - `use stdlib::crypto` (open namespace into scope; rejects ambiguity across multiple opens)
//! - `use stdlib::json as json` (short prefix alias; rejects duplicates & namespace-root collisions)
//!
//! `parse_module` preserves `Item::Use` verbatim so `sal fmt` and `sal-sace` keep `use` lines
//! intact; checking, multi-file loading, and MIR/target resolution expand each file's `Item::Use`
//! declarations against the cross-file symbol index so one file's `use` never leaks into another.

mod expand;

use super::{CheckError, Diagnostic, diag};
use crate::ast::{Item, Module, UseDecl, Visibility, qualify};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct OpenIndex {
    pub(super) types: BTreeMap<String, Vec<(String, Visibility)>>,
    pub(super) choices: BTreeMap<String, Vec<(String, Visibility)>>,
    pub(super) values: BTreeMap<String, Vec<(String, Visibility)>>,
    pub(super) top_types: BTreeSet<String>,
    pub(super) top_choices: BTreeSet<String>,
    pub(super) top_values: BTreeSet<String>,
    pub(super) ns_roots: BTreeSet<String>,
    pub(super) own_types: BTreeMap<String, BTreeSet<String>>,
    pub(super) own_values: BTreeMap<String, BTreeSet<String>>,
}

#[derive(Default, Clone)]
pub(super) struct UseScope {
    pub(super) aliases: BTreeMap<String, String>,
    pub(super) opens: Vec<String>,
}

impl OpenIndex {
    // @sace-calls add_type
    // @sace-calls add_value
    pub(super) fn from_items<'a>(items: impl IntoIterator<Item = &'a Item>) -> Self {
        let mut idx = Self::default();
        for item in items {
            if matches!(item, Item::Use(_)) {
                continue;
            }
            let ns = item.namespace_path();
            if let Some(root) = ns.first() {
                idx.ns_roots.insert(root.clone());
            }
            let ns_key = ns.join("::");
            let vis = item.visibility();
            match item {
                Item::Unit(u) => idx.add_type(&ns_key, &u.name, vis, false),
                Item::TypeAlias(t) => idx.add_type(&ns_key, &t.name, vis, false),
                Item::Record(r) => idx.add_type(&ns_key, &r.name, vis, false),
                Item::Choice(c) => {
                    idx.add_type(&ns_key, &c.name, vis, true);
                    for v in &c.variants {
                        idx.add_value(&ns_key, &v.name, vis);
                    }
                }
                Item::Fn(f) => idx.add_value(&ns_key, &f.sig.name, vis),
                Item::ExternFn(sig) => idx.add_value(&ns_key, &sig.name, vis),
                Item::Global(g) => idx.add_value(&ns_key, &g.name, vis),
                Item::Const(c) => idx.add_value(&ns_key, &c.name, vis),
                Item::Flags(f) => idx.add_type(&ns_key, &f.name, vis, false),
                Item::Test(_) | Item::Law(_) | Item::Use(_) => {}
            }
        }
        idx
    }

    fn add_type(&mut self, ns: &str, name: &str, vis: Visibility, is_choice: bool) {
        if ns.is_empty() {
            self.top_types.insert(name.to_string());
            if is_choice {
                self.top_choices.insert(name.to_string());
            }
            return;
        }
        self.own_types.entry(ns.to_string()).or_default().insert(name.to_string());
        self.types.entry(name.to_string()).or_default().push((ns.to_string(), vis));
        if is_choice {
            self.choices.entry(name.to_string()).or_default().push((ns.to_string(), vis));
        }
    }

    fn add_value(&mut self, ns: &str, name: &str, vis: Visibility) {
        if ns.is_empty() {
            self.top_values.insert(name.to_string());
            return;
        }
        self.own_values.entry(ns.to_string()).or_default().insert(name.to_string());
        self.values.entry(name.to_string()).or_default().push((ns.to_string(), vis));
    }
}

fn expand_target_path(path: &[String], scopes: &BTreeMap<Vec<String>, UseScope>, ns: &[String]) -> String {
    let Some((first, rest)) = path.split_first() else {
        return String::new();
    };
    let mut head = first.clone();
    for depth in (0..=ns.len()).rev() {
        if let Some(target) = scopes.get(&ns[..depth]).and_then(|s| s.aliases.get(first)) {
            head = target.clone();
            break;
        }
    }
    if rest.is_empty() {
        head
    } else {
        format!("{head}::{}", rest.join("::"))
    }
}

// @sace-calls expand_target_path
fn build_scopes(
    uses: &[&UseDecl],
    index: Option<&OpenIndex>,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<Vec<String>, UseScope> {
    let mut scopes: BTreeMap<Vec<String>, UseScope> = BTreeMap::new();
    for u in uses {
        let target = expand_target_path(&u.path, &scopes, &u.namespace);
        let scope = scopes.entry(u.namespace.clone()).or_default();
        if let Some(short) = &u.alias {
            if target == *short {
                diags.push(diag(
                    &u.name,
                    u.span,
                    format!("namespace alias `{short}` cannot alias itself"),
                    None,
                ));
                continue;
            }
            if scope.aliases.contains_key(short) {
                diags.push(diag(
                    &u.name,
                    u.span,
                    format!("duplicate namespace alias `{short}`"),
                    None,
                ));
                continue;
            }
            if let Some(idx) = index {
                if idx.ns_roots.contains(short) {
                    diags.push(diag(
                        &u.name,
                        u.span,
                        format!("namespace alias `{short}` collides with existing namespace `{short}`"),
                        None,
                    ));
                    continue;
                }
                if idx.top_choices.contains(short) {
                    diags.push(diag(
                        &u.name,
                        u.span,
                        format!("namespace alias `{short}` collides with top-level choice `{short}`"),
                        None,
                    ));
                    continue;
                }
            }
            scope.aliases.insert(short.clone(), target);
        } else if !scope.opens.contains(&target) {
            scope.opens.push(target);
        }
    }
    scopes
}

fn active_scope_for(item_ns: &[String], scopes: &BTreeMap<Vec<String>, UseScope>) -> UseScope {
    let mut merged = UseScope::default();
    for depth in 0..=item_ns.len() {
        if let Some(s) = scopes.get(&item_ns[..depth]) {
            for (k, v) in &s.aliases {
                merged.aliases.insert(k.clone(), v.clone());
            }
        }
    }
    for depth in (0..=item_ns.len()).rev() {
        if let Some(s) = scopes.get(&item_ns[..depth]) {
            for open in &s.opens {
                if !merged.opens.contains(open) {
                    merged.opens.push(open.clone());
                }
            }
        }
    }
    merged
}

/// Expands all `Item::Use` declarations in a single `Module` and returns a `Module` with `Item::Use`
/// stripped and all aliased/opened paths resolved.
// @sace-calls expand_uses_in_files
pub fn expand_uses_in_module(module: &Module) -> Result<Module, CheckError> {
    expand_uses_in_files(std::slice::from_ref(module))
}

/// Expands each file's `Item::Use` declarations strictly within that file against the combined
/// cross-file symbol index of `files`, returning one merged `Module` without `Item::Use` items.
// @sace-calls from_items
// @sace-calls build_scopes
// @sace-calls active_scope_for
// @sace-calls expand_item
pub fn expand_uses_in_files(files: &[Module]) -> Result<Module, CheckError> {
    let has_any_use = files.iter().any(|m| m.items.iter().any(|i| matches!(i, Item::Use(_))));
    if !has_any_use {
        let items = files.iter().flat_map(|m| m.items.iter().cloned()).collect();
        return Ok(Module { items });
    }
    let index = OpenIndex::from_items(files.iter().flat_map(|m| m.items.iter()));
    let per_file = crate::parallel::par_map(files, 4, |file| {
        let mut f_diags = Vec::new();
        let uses: Vec<&UseDecl> = file.items.iter().filter_map(|i| if let Item::Use(u) = i { Some(u) } else { None }).collect();
        let scopes = build_scopes(&uses, Some(&index), &mut f_diags);
        let mut f_items = Vec::with_capacity(file.items.len());
        for item in &file.items {
            if matches!(item, Item::Use(_)) {
                continue;
            }
            let mut cloned = item.clone();
            if !scopes.is_empty() {
                let active = active_scope_for(cloned.namespace_path(), &scopes);
                expand::expand_item(&index, &active, &mut cloned, &mut f_diags);
            }
            f_items.push(cloned);
        }
        (f_items, f_diags)
    });
    let mut diags = Vec::new();
    let mut out_items = Vec::new();
    for (f_items, f_diags) in per_file {
        out_items.extend(f_items);
        diags.extend(f_diags);
    }
    if diags.is_empty() {
        Ok(Module { items: out_items })
    } else {
        Err(CheckError { diagnostics: diags })
    }
}

/// Owned, zero-clone variant of [`expand_uses_in_files`] that expands each file in place.
// @sace-calls from_items
// @sace-calls build_scopes
// @sace-calls active_scope_for
// @sace-calls expand_item
pub fn expand_uses_in_files_owned(mut files: Vec<Module>) -> Result<Module, CheckError> {
    let has_any_use = files.iter().any(|m| m.items.iter().any(|i| matches!(i, Item::Use(_))));
    if !has_any_use {
        let total = files.iter().map(|m| m.items.len()).sum();
        let mut items = Vec::with_capacity(total);
        for file in files {
            items.extend(file.items);
        }
        return Ok(Module { items });
    }
    let index = OpenIndex::from_items(files.iter().flat_map(|m| m.items.iter()));
    let per_file_diags = crate::parallel::par_map_mut(&mut files, 4, |file| {
        let mut f_diags = Vec::new();
        let uses: Vec<&UseDecl> = file.items.iter().filter_map(|i| if let Item::Use(u) = i { Some(u) } else { None }).collect();
        let scopes = build_scopes(&uses, Some(&index), &mut f_diags);
        file.items.retain(|i| !matches!(i, Item::Use(_)));
        if !scopes.is_empty() {
            for item in &mut file.items {
                let active = active_scope_for(item.namespace_path(), &scopes);
                expand::expand_item(&index, &active, item, &mut f_diags);
            }
        }
        f_diags
    });
    let diags: Vec<Diagnostic> = per_file_diags.into_iter().flatten().collect();
    if !diags.is_empty() {
        return Err(CheckError { diagnostics: diags });
    }
    let total = files.iter().map(|m| m.items.len()).sum();
    let mut out_items = Vec::with_capacity(total);
    for file in files {
        out_items.extend(file.items);
    }
    Ok(Module { items: out_items })
}

/// Expands one item against its container's `UseDecl` list and a cross-container `context_items`
/// slice (for scoped incremental checking in `sal-sace`).
// @sace-calls from_items
// @sace-calls build_scopes
// @sace-calls active_scope_for
// @sace-calls expand_item
pub fn expand_item_uses(
    item: &Item,
    container_uses: &[UseDecl],
    context_items: &[&Item],
) -> Result<Item, CheckError> {
    if container_uses.is_empty() || matches!(item, Item::Use(_)) {
        return Ok(item.clone());
    }
    let index = OpenIndex::from_items(context_items.iter().copied());
    let use_refs: Vec<&UseDecl> = container_uses.iter().collect();
    let mut diags = Vec::new();
    let scopes = build_scopes(&use_refs, Some(&index), &mut diags);
    let mut cloned = item.clone();
    let active = active_scope_for(cloned.namespace_path(), &scopes);
    expand::expand_item(&index, &active, &mut cloned, &mut diags);
    if diags.is_empty() {
        Ok(cloned)
    } else {
        Err(CheckError { diagnostics: diags })
    }
}

/// Candidate qualified symbol names that a raw reference `raw_name` inside `item_ns` may denote
/// given `container_uses` (for dependency edge linking and scoped closure fetching in `sal-sace`).
// @sace-calls build_scopes
// @sace-calls active_scope_for
#[must_use]
pub fn collect_use_ref_candidates(
    item_ns: &[String],
    container_uses: &[UseDecl],
    raw_name: &str,
) -> Vec<String> {
    let mut out = Vec::new();
    let use_refs: Vec<&UseDecl> = container_uses.iter().collect();
    let mut ignored = Vec::new();
    let scopes = build_scopes(&use_refs, None, &mut ignored);
    let active = active_scope_for(item_ns, &scopes);

    if let Some((head, tail)) = raw_name.split_once("::") {
        if let Some(target) = active.aliases.get(head) {
            out.push(format!("{target}::{tail}"));
        }
        out.push(raw_name.to_string());
        for open in &active.opens {
            out.push(format!("{open}::{raw_name}"));
        }
    } else {
        if !item_ns.is_empty() {
            out.push(qualify(item_ns, raw_name));
        }
        out.push(raw_name.to_string());
        for open in &active.opens {
            out.push(format!("{open}::{raw_name}"));
        }
    }
    out
}
