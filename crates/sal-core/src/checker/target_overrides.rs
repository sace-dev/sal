//! Checking and target-selection helpers for zero-`#ifdef` `target(...)` function overrides.

use super::{Diagnostic, FnChecker, LocalBinding, SymbolTable, defer, loops};
use crate::ast::{FnDecl, Item, Module, ParamMode, Stmt, TypeExpr, qualify};
use crate::targets::TargetId;
use std::collections::{BTreeMap, BTreeSet};

/// Non-identifier separator between a base function name and its `target(...)` spec companion.
/// Matches `SPEC_REQUIRES_PREFIX` / `SPEC_LAW_PREFIX` so no user SAL identifier can collide.
pub const TARGET_OVERRIDE_SPEC_SEP: &str = "#target_";

/// Returns the statement slice that executes for `target` on `fn_decl`: the matching
/// `target(...)` override body if present, otherwise the `default` body.
#[must_use]
pub fn select_target_body(fn_decl: &FnDecl, target: TargetId) -> &[Stmt] {
    fn_decl
        .target_overrides
        .iter()
        .find(|ov| ov.target == target)
        .map_or(fn_decl.body.as_slice(), |ov| ov.body.as_slice())
}

/// True when any function in `module` declares at least one `target(...)` override.
#[must_use]
pub fn module_has_target_overrides(module: &Module) -> bool {
    module
        .items
        .iter()
        .any(|item| matches!(item, Item::Fn(f) if !f.target_overrides.is_empty()))
}

/// Returns a copy of `module` with every function's body replaced by its selected body for
/// `target` and `target_overrides` cleared, ready for target-specific lowering or emission.
#[must_use]
// @sace-calls select_target_body
pub fn resolve_module_for_target(module: &Module, target: TargetId) -> Module {
    let items = module
        .items
        .iter()
        .map(|item| match item {
            Item::Fn(f) if !f.target_overrides.is_empty() => {
                let mut resolved = f.clone();
                resolved.body = select_target_body(f, target).to_vec();
                resolved.target_overrides.clear();
                Item::Fn(resolved)
            }
            other => other.clone(),
        })
        .collect();
    Module { items }
}

/// Companion spec function name for `fn_name`'s `target` override during proof lowering.
#[must_use]
pub fn target_override_spec_name(fn_name: &str, target: TargetId) -> String {
    format!("{fn_name}{TARGET_OVERRIDE_SPEC_SEP}{}", target.keyword())
}

/// If `name` is a synthesized target-override companion (`<base>#target_<kw>`), returns `<base>`.
#[must_use]
pub fn target_override_base_name(name: &str) -> Option<&str> {
    let (base, kw) = name.rsplit_once(TARGET_OVERRIDE_SPEC_SEP)?;
    TargetId::parse_keyword(kw).map(|_| base)
}

/// Qualifies `name` under `namespace` without double-qualifying already-resolved `a::b` names.
#[must_use]
pub fn qualify_idempotent(namespace: &[String], name: &str) -> String {
    if name.contains("::") { name.to_string() } else { qualify(namespace, name) }
}

/// Expands every `target(...)` override in `module` into a companion function sharing the exact
/// same signature and `requires`/`ensures` contracts so spec/FIR/prover pipelines verify both
/// `default` and every override body.
#[must_use]
// @sace-calls target_override_spec_name
pub fn expand_module_target_overrides_for_spec(module: &Module) -> Module {
    let mut items = Vec::with_capacity(module.items.len());
    for item in &module.items {
        match item {
            Item::Fn(f) if !f.target_overrides.is_empty() => {
                let mut base = f.clone();
                base.target_overrides.clear();
                items.push(Item::Fn(base));
                for ov in &f.target_overrides {
                    let mut sig = f.sig.clone();
                    sig.name = target_override_spec_name(&f.sig.name, ov.target);
                    sig.span = ov.span;
                    items.push(Item::Fn(FnDecl {
                        sig,
                        export_name: f.export_name.clone(),
                        contracts: f.contracts.clone(),
                        guarantees: f.guarantees.clone(),
                        body: ov.body.clone(),
                        target_overrides: Vec::new(),
                    }));
                }
            }
            other => items.push(other.clone()),
        }
    }
    Module { items }
}

// @sace-calls link_handle_params
fn make_fn_checker<'a>(
    law: bool,
    f: &'a FnDecl,
    table: &'a SymbolTable,
    diags: &'a mut Vec<Diagnostic>,
) -> FnChecker<'a> {
    let mut locals = BTreeMap::new();
    let mut next_binding_id = 0_u64;
    for p in &f.sig.params {
        locals.insert(
            p.name.clone(),
            LocalBinding {
                id: next_binding_id,
                ty: p.ty.clone(),
                mutable: p.mode == ParamMode::Edit
                    || (p.mode == ParamMode::Take && !table.is_must_type(&p.ty)),
                is_must: table.is_must_type(&p.ty) && p.mode == ParamMode::Take,
                span: p.span,
                scope: 0,
            },
        );
        next_binding_id += 1;
    }
    let mut checker = FnChecker {
        symbol: &f.sig.name,
        sig: &f.sig,
        table,
        locals,
        moved_ids: BTreeSet::new(),
        next_binding_id,
        diags,
        in_ensures: false,
        in_contract: false,
        spec: law.then_some(loops::SpecContext::Predicate),
        depth: 0,
        loop_stack: Vec::new(),
        diverged_expr: false,
        slice_borrows: BTreeMap::new(),
        handle_aliases: BTreeMap::new(),
        temp_borrows: Vec::new(),
        closure_edits: BTreeMap::new(),
        call_seed: Vec::new(),
        deferred_must_ids: BTreeSet::new(),
        defer_frames: vec![defer::DeferFrame::default()],
        defer_pending_mutated: BTreeSet::new(),
        in_defer: false,
        legacy_handles: BTreeMap::new(),
        read_only: BTreeSet::new(),
    };
    checker.link_handle_params();
    checker
}

/// Rejects duplicate `target(X)` overrides on `f` and type-, effect-, MVS-, secret-, and
/// linearity-checks every override body against `f.sig` with a fresh checker scope.
// @sace-calls make_fn_checker
pub(super) fn check_target_overrides(
    law: bool,
    f: &FnDecl,
    table: &SymbolTable,
    diags: &mut Vec<Diagnostic>,
) {
    if f.target_overrides.is_empty() {
        return;
    }
    let mut seen = BTreeSet::new();
    for ov in &f.target_overrides {
        if !seen.insert(ov.target) {
            diags.push(Diagnostic {
                symbol: f.sig.name.clone(),
                line: ov.span.line,
                col: ov.span.col,
                message: format!(
                    "duplicate `target({})` override on function `{}`",
                    ov.target.keyword(),
                    f.sig.name
                ),
                suggestion: Some(format!(
                    "remove the duplicate `target({})` block",
                    ov.target.keyword()
                )),
            });
        }
        let mut checker = make_fn_checker(law, f, table, diags);
        let returned = checker.check_stmts(&ov.body);
        checker.pop_defer_frame(!returned, ov.span);
        if !returned {
            checker.check_no_unconsumed_must(ov.span);
            if !table.types_equal(&f.sig.ret, &TypeExpr::unit()) {
                checker.push(
                    ov.span,
                    format!(
                        "`target({})` override of function `{}` returns `{}` but not all control-flow paths return a value",
                        ov.target.keyword(),
                        f.sig.name,
                        f.sig.ret
                    ),
                    Some("add a `return` statement on all control-flow paths".to_string()),
                );
            }
        }
    }
}

/// Zero-clone target resolution: borrows `module` when it has no `target(...)` overrides,
/// otherwise returns an owned copy resolved for `target`.
#[must_use]
// @sace-calls module_has_target_overrides
// @sace-calls resolve_module_for_target
pub fn resolve_module_for_target_cow(module: &Module, target: TargetId) -> std::borrow::Cow<'_, Module> {
    if module_has_target_overrides(module) {
        std::borrow::Cow::Owned(resolve_module_for_target(module, target))
    } else {
        std::borrow::Cow::Borrowed(module)
    }
}

/// Zero-clone spec expansion: borrows `module` when it has no `target(...)` overrides,
/// otherwise expands overrides into companion spec functions sharing the same contracts.
#[must_use]
// @sace-calls module_has_target_overrides
// @sace-calls expand_module_target_overrides_for_spec
pub fn expand_module_target_overrides_for_spec_cow(module: &Module) -> std::borrow::Cow<'_, Module> {
    if module_has_target_overrides(module) {
        std::borrow::Cow::Owned(expand_module_target_overrides_for_spec(module))
    } else {
        std::borrow::Cow::Borrowed(module)
    }
}
