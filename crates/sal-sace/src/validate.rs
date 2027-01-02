//! Scoped O(|to_check| + deg) semantic validation, symbol analysis, and parsing for SAL.

mod ext_libs;
mod uses;

use crate::LANGUAGE;
use crate::refs::{returns_fn_value, symbol_refs, symbol_refs_with};
use sace_engine::{ParsedSymbol, SyntaxError};
use sace_model::{
    Contract, DependencyEdge, Diagnostic, EdgeKind, Snapshot, SymbolId, SymbolVersion,
};
use sal_core::checker::SymbolTable;
use sal_core::{
    Item, SymbolRefKind, UseDecl, Visibility, check_symbol_against, collect_use_ref_candidates,
    extract_contract, parse_item, qualify,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

/// One item discovered while expanding a symbol dependency closure in [`expand_symbol_closure`].
pub(crate) enum ClosureEvent<'a> {
    Live(&'a SymbolId, &'a SymbolVersion, &'a mut BTreeSet<SymbolId>, &'a mut BTreeSet<String>),
    MissingId(SymbolId),
    UnresolvedName(String),
}

/// Qualified names a reference written inside `namespace` may denote: the same
/// namespace first, then the top level. Qualified references denote themselves.
pub(crate) fn ref_candidates(namespace: &[String], name: &str) -> Vec<String> {
    if namespace.is_empty() || name.contains("::") { vec![name.to_string()] }
    else { vec![qualify(namespace, name), name.to_string()] }
}

/// Qualified variant/member names of a choice or flags symbol (`ns::Red` / `ns::Flags::Read`).
pub(crate) fn choice_variant_names(sv: &SymbolVersion) -> Vec<String> {
    if !matches!(sv.kind.as_str(), "choice" | "must_choice" | "flags") {
        return Vec::new();
    }
    match parse_item(&sv.body) {
        Ok(Item::Choice(c)) => c.variants.iter().map(|v| qualify(&c.namespace, &v.name)).collect(),
        Ok(Item::Flags(f)) => f
            .members
            .iter()
            .map(|m| qualify(&f.namespace, &format!("{}::{}", f.name, m.name)))
            .collect(),
        _ => Vec::new(),
    }
}

/// SACE visibility label of a SAL item.
pub(crate) fn visibility_label(item: &Item) -> &'static str {
    match item.visibility() { Visibility::Public => "pub", Visibility::Private => "private" }
}

/// Resolve extracted AST symbol references (closure bodies included) into SACE dependency edges.
// @sace-calls collect_use_ref_candidates
// @sace-calls symbol_refs_with
pub fn resolve_ref_edges(
    item: &Item,
    container_uses: &[UseDecl],
    name_to_id: &BTreeMap<String, SymbolId>,
    returns_fn: &dyn Fn(&SymbolId) -> bool,
) -> BTreeSet<DependencyEdge> {
    let callee_returns_fn = |name: &str| {
        collect_use_ref_candidates(item.namespace_path(), container_uses, name)
            .iter()
            .find_map(|candidate| name_to_id.get(candidate))
            .is_some_and(returns_fn)
    };
    let mut refs = BTreeSet::new();
    for r in symbol_refs_with(item, &callee_returns_fn) {
        let target = collect_use_ref_candidates(item.namespace_path(), container_uses, &r.name)
            .iter()
            .find_map(|candidate| name_to_id.get(candidate));
        let edge = match target {
            Some(target_id) => DependencyEdge {
                to: target_id.clone(),
                kind: match r.kind {
                    SymbolRefKind::Calls => EdgeKind::Calls,
                    SymbolRefKind::TypeRef => EdgeKind::TypeRef,
                },
            },
            None => DependencyEdge {
                to: r.name,
                kind: EdgeKind::Unresolved,
            },
        };
        refs.insert(edge);
    }
    refs
}

// @sace-calls container_uses_for
// @sace-calls collect_use_ref_candidates
// @sace-calls collect_method_deps
// @sace-calls symbol_refs
fn collect_symbol_deps(
    snapshot: &Snapshot,
    sv: &SymbolVersion,
    item: &Item,
    language: &str,
    ids: &mut BTreeSet<SymbolId>,
    names: &mut BTreeSet<String>,
) {
    let container_uses = uses::container_uses_for(snapshot, &sv.container_id, language);
    names.insert(sv.display_name.clone());
    for edge in &sv.refs {
        if edge.kind != EdgeKind::Unresolved {
            ids.insert(edge.to.clone());
        } else {
            names.extend(collect_use_ref_candidates(item.namespace_path(), &container_uses, &edge.to));
        }
    }
    for r in symbol_refs(item) {
        names.extend(collect_use_ref_candidates(item.namespace_path(), &container_uses, &r.name));
    }
    uses::collect_method_deps(item, &container_uses, names);
}

/// Expands a transitive symbol dependency frontier `(frontier_ids, frontier_names)` in
/// `snapshot`, resolving both symbol display names and choice variant names (`ns::Red` / `Red`).
// @sace-calls choice_variant_names
pub(crate) fn expand_symbol_closure(
    snapshot: &Snapshot,
    visited_ids: &mut BTreeSet<SymbolId>,
    frontier: (BTreeSet<SymbolId>, BTreeSet<String>),
    on_event: impl FnMut(ClosureEvent<'_>),
) {
    expand_symbol_closure_for(snapshot, LANGUAGE, visited_ids, frontier, on_event);
}

pub(crate) fn expand_symbol_closure_for(
    snapshot: &Snapshot,
    language: &str,
    visited_ids: &mut BTreeSet<SymbolId>,
    (mut frontier_ids, mut frontier_names): (BTreeSet<SymbolId>, BTreeSet<String>),
    mut on_event: impl FnMut(ClosureEvent<'_>),
) {
    let mut visited_names: BTreeSet<String> = BTreeSet::new();

    while !frontier_ids.is_empty() || !frontier_names.is_empty() {
        let (mut next_ids, mut next_names) = (BTreeSet::new(), BTreeSet::new());

        for dep_id in frontier_ids {
            if !visited_ids.insert(dep_id.clone()) {
                continue;
            }
            if let Some(sv) = snapshot
                .symbols
                .get(&dep_id)
                .filter(|sv| sv.alive && sv.language == language)
            {
                on_event(ClosureEvent::Live(&dep_id, sv, &mut next_ids, &mut next_names));
            } else {
                on_event(ClosureEvent::MissingId(dep_id));
            }
        }

        let unseen: BTreeSet<String> = frontier_names
            .into_iter()
            .filter(|name| visited_names.insert(name.clone()))
            .collect();

        if !unseen.is_empty() {
            let mut matched = BTreeSet::new();
            for (id, sv) in snapshot.live_symbols() {
                if sv.language != language || sv.kind == "use" {
                    continue;
                }
                let mut hit = false;
                if unseen.contains(&sv.display_name) {
                    matched.insert(sv.display_name.clone());
                    hit = true;
                }
                for variant in choice_variant_names(sv) {
                    if unseen.contains(&variant) {
                        matched.insert(variant);
                        hit = true;
                    }
                }
                if hit && visited_ids.insert(id.clone()) {
                    on_event(ClosureEvent::Live(id, sv, &mut next_ids, &mut next_names));
                }
            }
            for name in unseen {
                if !matched.contains(&name) {
                    on_event(ClosureEvent::UnresolvedName(name));
                }
            }
        }

        frontier_ids = next_ids;
        frontier_names = next_names;
    }
}

// @sace-calls expand_symbol_closure
// @sace-calls collect_symbol_deps
// @sace-calls fill_unresolved_from_pool
fn expand_context_items(
    overlay_snapshot: &Snapshot,
    language: &str,
    target_items: &BTreeMap<SymbolId, Item>,
    frontier_ids: BTreeSet<SymbolId>,
    frontier_names: BTreeSet<String>,
    ext_pool: &ext_libs::ExternalLibPool,
) -> BTreeMap<SymbolId, Item> {
    let mut context_items = target_items.clone();
    let mut visited_ids: BTreeSet<SymbolId> = context_items.keys().cloned().collect();
    let mut unresolved_names: BTreeSet<String> = BTreeSet::new();
    expand_symbol_closure_for(
        overlay_snapshot,
        language,
        &mut visited_ids,
        (frontier_ids, frontier_names),
        |event| match event {
            ClosureEvent::Live(dep_id, sv, next_ids, next_names)
                if sv.kind != "use" =>
            {
                if let Ok(item) = parse_item(&sv.body) {
                    collect_symbol_deps(overlay_snapshot, sv, &item, language, next_ids, next_names);
                    context_items.insert(dep_id.clone(), item);
                }
            }
            ClosureEvent::UnresolvedName(name) => {
                unresolved_names.insert(name);
            }
            ClosureEvent::Live(..) | ClosureEvent::MissingId(_) => {}
        },
    );
    if !unresolved_names.is_empty() {
        let existing_names: BTreeSet<String> = context_items
            .values()
            .filter(|i| !matches!(i, Item::Use(_)))
            .map(Item::qualified_name)
            .collect();
        ext_libs::fill_unresolved_from_pool(
            ext_pool,
            unresolved_names,
            &existing_names,
            &mut context_items,
        );
    }
    context_items
}

pub fn check_scoped_snapshot(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
) -> Result<(), Vec<Diagnostic>> {
    check_scoped_snapshot_for(overlay_snapshot, to_check, LANGUAGE)
}

pub(crate) fn check_scoped_snapshot_for(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    language: &str,
) -> Result<(), Vec<Diagnostic>> {
    check_scoped_snapshot_with_pool(overlay_snapshot, to_check, language, ext_libs::env_pool())
}

pub(crate) fn check_scoped_snapshot_with_configured_compiler_for(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    language: &str,
) -> Result<(), Vec<Diagnostic>> {
    match project_compiler::configured_for(language) {
        Some(c) => check_scoped_snapshot_with_compiler_for(overlay_snapshot, to_check, c, language),
        None => check_scoped_snapshot_for(overlay_snapshot, to_check, language),
    }
}

/// Validates `to_check` using an explicit list of external `.sal` library directories.
pub fn check_scoped_snapshot_with_lib_dirs(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    lib_dirs: &[PathBuf],
) -> Result<(), Vec<Diagnostic>> {
    let pool = ext_libs::load_external_pool(lib_dirs);
    check_scoped_snapshot_with_pool(overlay_snapshot, to_check, LANGUAGE, &pool)
}

fn check_scoped_snapshot_with_pool(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    language: &str,
    ext_pool: &ext_libs::ExternalLibPool,
) -> Result<(), Vec<Diagnostic>> {
    let mut target_items: BTreeMap<SymbolId, Item> = BTreeMap::new();
    let mut needed_ids: BTreeSet<SymbolId> = BTreeSet::new();
    let mut needed_names: BTreeSet<String> = BTreeSet::new();
    let mut diags: Vec<Diagnostic> = Vec::new();

    for sym_id in to_check {
        let Some(sv) = overlay_snapshot.symbols.get(sym_id) else { continue };
        if !sv.alive || sv.language != language { continue; }
        match parse_item(&sv.body) {
            Ok(item) => {
                if !matches!(item, Item::Use(_)) {
                    collect_symbol_deps(overlay_snapshot, sv, &item, language, &mut needed_ids, &mut needed_names);
                }
                target_items.insert(sym_id.clone(), item);
            }
            Err(e) => diags.push(Diagnostic {
                symbol_id: sym_id.clone(),
                line: e.line,
                message: e.message,
                suggestion: None,
            }),
        }
    }
    if !diags.is_empty() { return Err(diags); }

    let context_items = expand_context_items(overlay_snapshot, language, &target_items, needed_ids, needed_names, ext_pool);
    let target_ids: BTreeSet<SymbolId> = target_items.keys().cloned().collect();
    let expanded_context = uses::expand_context_uses(overlay_snapshot, &context_items, &target_ids, language, &mut diags);
    if !diags.is_empty() {
        return Err(diags);
    }

    let table = match SymbolTable::from_items(expanded_context.values()) {
        Ok(t) => t,
        Err(err) => {
            return Err(err
                .diagnostics
                .into_iter()
                .map(|d| Diagnostic {
                    symbol_id: d.symbol,
                    line: d.line,
                    message: d.message,
                    suggestion: d.suggestion,
                })
                .collect());
        }
    };

    for sym_id in &target_ids {
        let Some(item) = expanded_context.get(sym_id) else {
            continue;
        };
        if let Err(err) = check_symbol_against(item, &table) {
            for d in err.diagnostics {
                diags.push(Diagnostic {
                    symbol_id: sym_id.clone(),
                    line: d.line,
                    message: d.message,
                    suggestion: d.suggestion,
                });
            }
        }
    }

    if diags.is_empty() { Ok(()) } else { Err(diags) }
}

// @sace-calls container_uses_for
// @sace-calls resolve_ref_edges
// @sace-calls check_namespace
pub fn inspect_symbol_edges(
    overlay_snapshot: &Snapshot,
    symbol: &SymbolVersion,
) -> Result<(BTreeSet<DependencyEdge>, Contract), String> {
    let language = symbol.language.as_str();
    let item = parse_item(&symbol.body).map_err(|e| e.to_string())?;
    crate::wrapper::check_namespace(&symbol.display_name, &item)?;
    let contract = Contract::new(language, extract_contract(&item).surface);
    let container_uses = uses::container_uses_for(overlay_snapshot, &symbol.container_id, language);

    let mut name_to_id: BTreeMap<String, SymbolId> = BTreeMap::new();
    let mut variant_owners: Vec<(String, SymbolId)> = Vec::new();
    // @sace-calls choice_variant_names
    for (id, sv) in overlay_snapshot.live_symbols() {
        if sv.language == language && sv.kind != "use" {
            name_to_id.insert(sv.display_name.clone(), id.clone());
            variant_owners.extend(choice_variant_names(sv).into_iter().map(|v| (v, id.clone())));
        }
    }
    if !matches!(item, Item::Use(_)) {
        name_to_id.insert(item.qualified_name(), symbol.symbol_id.clone());
    }
    for (variant, owner) in variant_owners {
        name_to_id.entry(variant).or_insert(owner);
    }

    // @sace-calls returns_fn_value
    let returns_fn = |id: &SymbolId| {
        if *id == symbol.symbol_id {
            return returns_fn_value(&item);
        }
        overlay_snapshot
            .symbols
            .get(id)
            .filter(|sv| sv.alive && sv.language == language)
            .and_then(|sv| parse_item(&sv.body).ok())
            .is_some_and(|callee| returns_fn_value(&callee))
    };
    let refs = resolve_ref_edges(&item, &container_uses, &name_to_id, &returns_fn);
    Ok((refs, contract))
}

pub fn decode_sal_item(body: &str) -> Result<ParsedSymbol, String> {
    decode_sal_item_for(body, LANGUAGE)
}

pub(crate) fn decode_sal_item_for(body: &str, language: &str) -> Result<ParsedSymbol, String> {
    match parse_item(body) {
        Ok(item) => {
            let sc = extract_contract(&item);
            let source_comments = crate::import::index_source_comments(body);
            let doc = crate::import::leading_comments_for(&source_comments, &item).join("\n");
            Ok(ParsedSymbol {
                ok: true,
                kind: Some(item.kind_name().to_string()),
                namespace: Some(item.namespace().to_string()),
                display_name: Some(item.qualified_name()),
                visibility: Some(visibility_label(&item).to_string()),
                contract: Some(Contract::new(language, sc.surface)),
                doc: Some(doc),
                syntax_error: None,
            })
        }
        Err(e) => Ok(ParsedSymbol {
            ok: false,
            syntax_error: Some(SyntaxError {
                line: e.line,
                message: e.message,
            }),
            ..ParsedSymbol::default()
        }),
    }
}

mod project_compiler;

pub fn check_scoped_snapshot_with_compiler(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    compiler: &std::path::Path,
) -> Result<(), Vec<Diagnostic>> {
    check_scoped_snapshot_with_compiler_for(overlay_snapshot, to_check, compiler, LANGUAGE)
}

pub(crate) fn check_scoped_snapshot_with_compiler_for(
    overlay_snapshot: &Snapshot,
    to_check: &BTreeSet<SymbolId>,
    compiler: &std::path::Path,
    language: &str,
) -> Result<(), Vec<Diagnostic>> {
    if language == crate::SPUR_LANGUAGE {
        if let Some(verdict) =
            project_compiler::recheck_for(overlay_snapshot, to_check, compiler, language)
        {
            return verdict;
        }
    }
    check_scoped_snapshot_with_pool(overlay_snapshot, to_check, language, ext_libs::env_pool())
        .or_else(|refused| {
            project_compiler::recheck_for(overlay_snapshot, to_check, compiler, language)
                .unwrap_or(Err(refused))
        })
}
