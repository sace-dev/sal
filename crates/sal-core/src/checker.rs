use std::collections::{BTreeMap, BTreeSet};
use thiserror::Error;

mod builtins;
mod calls;
mod closure_rules;
mod closure_taint;
mod closures;
mod const_eval;
mod contracts;
mod ctors;
mod fn_types;
mod decls;
mod generic_calls;
mod handles;
mod containers;
mod generics;
mod slices;
mod traits;
mod typeprops;
mod wellformed;
mod exprs;
mod ffi;
mod match_stmt;
pub(crate) mod methods;
mod stmts;
mod table;
mod alias;
mod arrays;
mod binary;
mod bitwise;
mod branch_expr;
mod loops;
mod resolve;
mod uses;
pub mod targets;

pub use builtins::builtin_fn_sig;
pub use closures::syntactic_captures;
pub use generic_calls::{POLY_BUILTINS, poly_builtin_sig};
pub use methods::resolve_ufcs_sig;
pub use resolve::{NameIndex, resolve_module};
pub use uses::{collect_use_ref_candidates, expand_item_uses, expand_uses_in_files, expand_uses_in_files_owned, expand_uses_in_module};
pub use table::SymbolTable;

use crate::ast::{EffectSet, FnDecl, FnSig, Item, LawDecl, Module, ParamMode, Span, TypeExpr, qualify};
use serde::{Deserialize, Serialize};

pub(super) const MAX_CHECK_DEPTH: usize = 128;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Diagnostic {
    pub symbol: String,
    pub line: u32,
    pub col: u32,
    pub message: String,
    pub suggestion: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Error)]
#[error("SAL check failed with {} error(s)", .diagnostics.len())]
pub struct CheckError {
    pub diagnostics: Vec<Diagnostic>,
}

/// Check an entire SAL module (strictly local per symbol against the symbol table).
// @sace-calls check_module_with
pub fn check_module(module: &Module) -> Result<(), CheckError> {
    check_module_with(module, false)
}

/// [`check_module`] plus the container slot rule every compiled target shares (SAL-7):
/// `List` / `Queue` / `Pool` / `Id` elements and `Map` values must fit one 64-bit word, and
/// `Map` keys / `Set` elements must be 64-bit-or-narrower integers or `Bool`. The reference
/// interpreter keeps the permissive [`check_module`].
// @sace-calls check_module_with
pub fn check_module_native(module: &Module) -> Result<(), CheckError> {
    check_module_with(module, true)
}

/// Owned, zero-clone variant of [`check_module_native`]: resolves and checks every item in place.
// @sace-calls expand_uses_in_module
// @sace-calls resolve_item_in_place
// @sace-calls check_resolved_symbol
pub fn check_module_native_owned(mut module: Module) -> Result<Module, CheckError> {
    if module.items.iter().any(|i| matches!(i, Item::Use(_))) {
        module = uses::expand_uses_in_module(&module)?;
    }
    let mut table = SymbolTable::from_items(module.items.iter())?;
    table.native_words = true;
    let per_item = crate::parallel::par_map_mut(&mut module.items, 32, |item| {
        let mut diags = resolve::resolve_item_in_place(item, &table.index);
        check_resolved_symbol(item, &table, &mut diags);
        diags
    });
    let diags: Vec<Diagnostic> = per_item.into_iter().flatten().collect();
    if diags.is_empty() { Ok(module) } else { Err(CheckError { diagnostics: diags }) }
}

// @sace-calls expand_uses_in_module
fn check_module_with(module: &Module, native_words: bool) -> Result<(), CheckError> {
    let owned_expanded;
    let expanded: &Module = if module.items.iter().any(|i| matches!(i, Item::Use(_))) {
        owned_expanded = uses::expand_uses_in_module(module)?;
        &owned_expanded
    } else {
        module
    };
    let mut table = SymbolTable::from_items(expanded.items.iter())?;
    table.native_words = native_words;
    let errs = crate::parallel::par_map(&expanded.items, 32, |item| check_symbol_against(item, &table).err());
    let diags: Vec<Diagnostic> = errs.into_iter().flatten().flat_map(|e| e.diagnostics).collect();
    if diags.is_empty() {
        Ok(())
    } else {
        Err(CheckError { diagnostics: diags })
    }
}

/// Check a single symbol strictly locally against the declared contracts in `table`.
// @sace-calls resolve_item
// @sace-calls check_resolved_symbol
pub fn check_symbol_against(item: &Item, table: &SymbolTable) -> Result<(), CheckError> {
    let (resolved, mut diags) = resolve::resolve_item(item, &table.index);
    check_resolved_symbol(&resolved, table, &mut diags);
    if diags.is_empty() { Ok(()) } else { Err(CheckError { diagnostics: diags }) }
}

// @sace-calls reject_builtin_type_name
fn check_resolved_symbol(item: &Item, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    decls::reject_builtin_type_name(item, diags);
    match item {
        // @sace-calls check_type_alias_decl
        Item::TypeAlias(t) => refined::check_type_alias_decl(t, table, diags),
        Item::Unit(u) => {
            if !table.is_valid_type(&u.base) {
                diags.push(table::unknown_type_diag(
                    &u.name, u.span, format!("unknown base type `{}` for unit `{}`", u.base, u.name), &u.base,
                ));
            } else if !table::is_primitive_numeric_type(&u.base) {
                diags.push(diag(
                    &u.name, u.span, format!("unit `{}` requires a numeric base type, got `{}`", u.name, u.base),
                    Some("use a numeric base type (`Int`, `Int8`..`UInt64`, `Float32`, `Float64`, `Decimal`)".to_string()),
                ));
            }
        }
        // @sace-calls check_record_decl
        Item::Record(r) => decls::check_record_decl(r, table, diags),
        // @sace-calls check_choice_decl
        Item::Choice(c) => decls::check_choice_decl(c, table, diags),
        Item::Fn(f) => check_fn(false, f, table, diags),
        // @sace-calls reject_generic_sig
        // @sace-calls check_extern_ffi
        Item::ExternFn(sig) => {
            reject_generic_sig(&sig.name, sig, "`extern` functions", diags);
            check_sig(&sig.name, sig, table, diags);
            ffi::check_extern_ffi(sig, table, diags);
        }
        // A test is checked as a parameterless function returning `Unit`.
        // @sace-calls as_fn
        Item::Test(t) => check_fn(false, &t.as_fn(), table, diags),
        // @sace-calls check_law
        Item::Law(l) => check_law(l, table, diags),
        Item::Global(g) => {
            if !table.is_valid_type(&g.ty) {
                diags.push(table::unknown_type_diag(
                    &g.name, g.span, format!("unknown type `{}` for global `{}`", g.ty, g.name), &g.ty,
                ));
            }
        }
        Item::Const(c) => {
            if let Some(ty) = &c.ty && !table.is_valid_type(ty) {
                diags.push(table::unknown_type_diag(
                    &c.name, c.span, format!("unknown type `{ty}` for const `{}`", c.name), ty,
                ));
            }
        }
        Item::Flags(f) => {
            if let Some(ty) = &f.backing && !table.is_valid_type(ty) {
                diags.push(table::unknown_type_diag(
                    &f.name, f.span, format!("unknown backing type `{ty}` for flags `{}`", f.name), ty,
                ));
            }
        }
        Item::Use(_) => {},
    }
}

/// Foreign signatures have no per-instantiation body: no type parameters.
fn reject_generic_sig(owner: &str, sig: &FnSig, what: &str, diags: &mut Vec<Diagnostic>) {
    if !sig.type_params.is_empty() {
        diags.push(diag(
            owner,
            sig.span,
            format!("{what} cannot be generic (type parameters `{}`)", sig.type_params.join(", ")),
            Some("use concrete types in the signature".to_string()),
        ));
    }
}

fn check_sig(owner: &str, sig: &FnSig, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let scoped;
    let table = if sig.type_params.is_empty() {
        table
    } else {
        // @sace-calls scoped_for_sig
        scoped = table.scoped_for_sig(sig);
        &scoped
    };
    let mut seen = BTreeSet::new();
    for p in &sig.params {
        if !seen.insert(&p.name) {
            diags.push(diag(
                owner,
                p.span,
                format!("duplicate parameter `{}`", p.name),
                None,
            ));
        }
        if !table.is_valid_type(&p.ty) {
            diags.push(table::unknown_type_diag(
                owner,
                p.span,
                format!("unknown parameter type `{}`", p.ty),
                &p.ty,
            ));
        }
    }
    if !table.is_valid_type(&sig.ret) {
        diags.push(table::unknown_type_diag(
            owner,
            sig.span,
            format!("unknown return type `{}`", sig.ret),
            &sig.ret,
        ));
    }
    // @sace-calls sig_violations
    if sig.params.iter().all(|p| table.is_valid_type(&p.ty)) && table.is_valid_type(&sig.ret) {
        for (what, why) in table.sig_violations(sig) {
            diags.push(diag(owner, sig.span, format!("`{}` {what}: {why}", sig.name), None));
        }
    }
    for eff in &sig.effects.effects {
        if !EffectSet::is_valid_effect(eff) {
            diags.push(diag(
                owner,
                sig.span,
                format!("unknown effect `{eff}` (allowed effects: {})", crate::builtins::effects::effect_list()),
                None,
            ));
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct LocalBinding {
    pub(super) id: u64,
    pub(super) ty: TypeExpr,
    pub(super) mutable: bool,
    pub(super) is_must: bool,
    pub(super) span: Span,
    /// Block nesting depth the binding lives in (parameters are 0); deeper bindings die first.
    pub(super) scope: usize,
}

#[derive(Debug, Clone)]
pub(super) struct ScopeState {
    pub(super) locals: BTreeMap<String, LocalBinding>,
    pub(super) moved_ids: BTreeSet<u64>,
    pub(super) deferred_ids: BTreeSet<u64>,
}

pub(super) struct FnChecker<'a> {
    pub(super) symbol: &'a str,
    pub(super) sig: &'a FnSig,
    pub(super) table: &'a SymbolTable,
    pub(super) locals: BTreeMap<String, LocalBinding>,
    pub(super) moved_ids: BTreeSet<u64>,
    pub(super) next_binding_id: u64,
    pub(super) diags: &'a mut Vec<Diagnostic>,
    pub(super) in_ensures: bool,
    pub(super) in_contract: bool,
    pub(in crate::checker) spec: Option<loops::SpecContext>,
    pub(super) depth: usize,
    /// Each enclosing loop; `must` bindings at or above its watermark are loop-local.
    pub(super) loop_stack: Vec<loops::LoopFrame>,
    /// Set when the last checked expression diverged on every path (type `Never`).
    pub(super) diverged_expr: bool,
    /// Live local `Slice` / `StrSlice` views by binding id, with the storage they borrow.
    pub(super) slice_borrows: BTreeMap<u64, slices::SliceBorrow>,
    /// Bindings sharing one heap handle (`let ys = xs` over a `List`), by binding id.
    pub(super) handle_aliases: BTreeMap<u64, BTreeSet<u64>>,
    /// Storage borrowed by slice temporaries in the arguments of the calls being checked.
    pub(super) temp_borrows: Vec<(String, u64)>,
    /// Function-typed locals holding `edit` captures, by binding id, with the captured storage.
    pub(super) closure_edits: BTreeMap<u64, slices::SliceBorrow>,
    /// Exclusive accesses the next checked call makes before its arguments (the callee's own
    /// `edit` captures when calling through a closure).
    pub(super) call_seed: Vec<alias::PlaceAccess>,
    pub(super) deferred_must_ids: BTreeSet<u64>,
    pub(super) defer_frames: Vec<defer::DeferFrame>,
    pub(super) defer_pending_mutated: BTreeSet<u64>,
    pub(super) in_defer: bool,
    /// Immutable `Int` bindings made directly by an untyped container constructor
    /// (`let xs = listNew()`), by binding id, with their container family.
    pub(super) legacy_handles: BTreeMap<u64, &'static str>,
    /// Handle-holding bindings that may share a caller's `read` argument (or a closure's `read`
    /// capture): `read` parameters and their copies. Never mutated, `edit`-passed or moved.
    pub(super) read_only: BTreeSet<u64>,
}

impl<'a> FnChecker<'a> {
    fn push(&mut self, span: Span, message: impl Into<String>, suggestion: Option<String>) {
        self.diags.push(diag(self.symbol, span, message, suggestion));
    }
}

// @sace-calls scoped_for_sig
// @sace-calls check_contracts
fn check_fn(law: bool, f: &FnDecl, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    check_sig(&f.sig.name, &f.sig, table, diags);
    // Opaque type parameters are in scope (and possibly linear) throughout a generic body.
    let scoped;
    let table = if f.sig.type_params.is_empty() {
        table
    } else {
        scoped = table.scoped_for_sig(&f.sig);
        &scoped
    };
    let mut locals = BTreeMap::new();
    let mut next_binding_id = 0_u64;
    for p in &f.sig.params {
        locals.insert(
            p.name.clone(),
            LocalBinding {
                id: next_binding_id,
                ty: p.ty.clone(),
                mutable: p.mode == ParamMode::Edit || (p.mode == ParamMode::Take && !table.is_must_type(&p.ty)),
                is_must: table.is_must_type(&p.ty) && p.mode == ParamMode::Take,
                span: p.span,
                scope: 0,
            },
        );
        next_binding_id += 1;
    }

    let mut checker: FnChecker<'_> = FnChecker {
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
        call_seed: Vec::new(), deferred_must_ids: BTreeSet::new(), defer_frames: vec![defer::DeferFrame::default()], defer_pending_mutated: BTreeSet::new(), in_defer: false, legacy_handles: BTreeMap::new(), read_only: BTreeSet::new(),
    };
    // @sace-calls link_handle_params
    checker.link_handle_params();

    contracts::check_contracts(&mut checker, f);

    // Check body statements
    let returned = checker.check_stmts(&f.body);
    checker.pop_defer_frame(!returned, f.sig.span);
    if !returned { checker.check_no_unconsumed_must(f.sig.span);
        if !table.types_equal(&f.sig.ret, &TypeExpr::unit()) {
            checker.push(
                f.sig.span,
                format!(
                    "function `{}` returns `{}` but not all control-flow paths return a value",
                    f.sig.name, f.sig.ret
                ),
                Some("add a `return` statement on all control-flow paths".to_string()),
            );
        }
    }
    // @sace-calls check_target_overrides
    target_overrides::check_target_overrides(law, f, table, diags);
}

fn diag(
    symbol: &str,
    span: Span,
    message: impl Into<String>,
    suggestion: Option<String>,
) -> Diagnostic {
    Diagnostic {
        symbol: symbol.to_string(),
        line: span.line,
        col: span.col,
        message: message.into(),
        suggestion,
    }
}

pub fn effects_from(names: &[&str]) -> EffectSet {
    EffectSet {
        effects: names.iter().map(|s| (*s).to_string()).collect(),
    }
}

// A `law` is checked as a pure `Bool` function (`LawDecl::as_check_fn`: every `requires` /
// `ensures` clause must be a `Bool`, every `let` is typed in order, and calling an effectful
// function is the ordinary `effects none` error), plus the law-only rules: read-only
// parameters and no name shared with a function (a law becomes a Lean theorem of its own
// name next to the function definitions).
// @sace-calls as_check_fn
// @sace-calls resolve_item
// @sace-calls check_fn
/// Check one `law` against `table`.
fn check_law(law: &LawDecl, table: &SymbolTable, diags: &mut Vec<Diagnostic>) {
    let name = qualify(&law.namespace, &law.name);
    for p in law.params.iter().filter(|p| p.mode != ParamMode::Read) {
        diags.push(diag(
            &name,
            p.span,
            format!("law parameter `{}` must be read-only (`{}` given)", p.name, if p.mode == ParamMode::Edit { "edit" } else { "take" }),
            Some("drop the mode: a law only reads its inputs".to_string()),
        ));
    }
    // P2-14 / P2-17h: `sal test` generates every law input, and no generator produces a closure.
    // @sace-calls holds_fn
    for p in law.params.iter().filter(|p| table.holds_fn(&p.ty)) {
        diags.push(diag(
            &name,
            p.span,
            format!("law parameter `{}: {}` holds a function value, which `sal test` cannot generate", p.name, p.ty),
            Some("state the law over a concrete function instead (call it in the body), or test the property with a `test` block".to_string()),
        ));
    }
    if table.functions.contains_key(&name) {
        diags.push(diag(
            &name,
            law.span,
            format!("law `{name}` has the same name as a function"),
            Some("rename the law: it becomes a theorem next to the function's definition".to_string()),
        ));
    }
    let item = Item::Fn(law.as_check_fn());
    let (resolved, more) = resolve::resolve_item(&item, &table.index);
    diags.extend(more);
    if let Item::Fn(f) = resolved.as_ref() {
        check_fn(true, f, table, diags);
    }
}

mod defer;
mod fibers;
mod refined;
pub(crate) mod target_overrides;
mod float_math;
mod hints;
