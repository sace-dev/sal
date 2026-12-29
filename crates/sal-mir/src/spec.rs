//! Contract side-table: `requires` / `ensures` / `old(...)` kept apart for verification.
//!
//! Executable `SAL-MIR` ([`crate::mir::lower_module_to_mir`]) turns every contract clause into a
//! `TrapIf { code: TRAP_CONTRACT }`, which erases whether a check is a precondition or a
//! postcondition. [`lower_module_to_spec_mir`] leaves that lowering (and every backend) untouched
//! and builds a separate *spec view* of the same monomorphized module instead:
//!
//! * every function is lowered with its contracts stripped (its body MIR is otherwise exactly
//!   the executable lowering: same checks, same evaluation order);
//! * every contract clause becomes one pure `Bool` predicate function, lowered by the ordinary
//!   pipeline: `__sal_requires#<fn>#<i>(params)` and
//!   `__sal_ensures#<fn>#<i>(params, __old_<p>..., result)`;
//! * a [`MirContract`] side-table maps each function to its predicates in clause order.
//!
//! `ensures` parameters are the post-state values of every parameter, then one pre-state copy
//! `__old_<p>` per `edit` parameter (in declaration order), then `result` unless the function
//! returns `Unit`. `old(e)` is `e` with each `edit` parameter `p` read as `__old_p`; `read` /
//! `take` parameters cannot change, so their pre- and post-state values coincide.
//!
//! Predicates are named in the namespace of their function, so contract helpers resolve exactly
//! as in the function itself, and `--entry` tree-shaking keeps the helpers they call.
//!
//! Every `law` becomes clause predicates too (before monomorphization, so its clauses may use
//! generic helpers): `__sal_law#<law>#req#<i>(params)` and `__sal_law#<law>#ens#<i>(params)`,
//! whose bodies are the law's `let`s preceding the clause followed by `return <clause>`; the
//! [`MirLaw`] side-table lists them. With `entries`, only laws named in `entries` are kept.

use crate::mir::{MirError, MirModule};
use sal_core::ast::{
    ContractClause, EffectSet, Expr, FnDecl, FnSig, Item, LawClause, LawDecl, LawProof, Module, Param, ParamMode,
    Pattern, Stmt, TypeExpr, qualify,
};
use std::collections::{BTreeMap, BTreeSet};

/// Name prefix of a synthesized `requires` clause predicate.
pub const SPEC_REQUIRES_PREFIX: &str = "__sal_requires#";

/// Name prefix of a synthesized `ensures` clause predicate.
pub const SPEC_ENSURES_PREFIX: &str = "__sal_ensures#";

/// Name prefix of the pre-state copy of an `edit` parameter inside `ensures` predicates.
pub const SPEC_OLD_PREFIX: &str = "__old_";

/// Name of the return value parameter of `ensures` predicates.
pub const SPEC_RESULT: &str = "result";

/// Name prefix of a synthesized `law` clause predicate.
pub const SPEC_LAW_PREFIX: &str = "__sal_law#";

/// One `law`, as clause predicate functions of [`SpecModule::mir`] (all take the law's
/// parameters, in order).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirLaw {
    /// Qualified law name.
    pub name: String,
    /// `requires` clause predicates (assumptions) in source order.
    pub requires: Vec<String>,
    /// `ensures` clause predicates (obligations) in source order.
    pub ensures: Vec<String>,
    pub proof: LawProof,
}

/// The contract of one function, as predicate functions of [`SpecModule::mir`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirContract {
    /// MIR name of the function.
    pub function: String,
    /// `requires` clause predicates in source order (parameters: the function's parameters).
    pub requires: Vec<String>,
    /// `ensures` clause predicates in source order (parameters: see [`Self::ensures_params`]).
    pub ensures: Vec<String>,
    /// The `edit` parameters, in declaration order: each has an `__old_<p>` pre-state copy.
    pub old_params: Vec<String>,
    /// `true` when `ensures` predicates take a trailing `result` parameter.
    pub has_result: bool,
    /// `true` when an `ensures` snapshot `old(e)` is not surely a scalar (see `spec_old_scalar`).
    pub old_opaque: bool,
}

impl MirContract {
    /// Parameter names of every `ensures` predicate: the function's parameters (post-state),
    /// the `__old_<p>` copies, then `result` when present.
    #[must_use]
    pub fn ensures_params(&self, fn_params: &[String]) -> Vec<String> {
        let olds = self.old_params.iter().map(|p| format!("{SPEC_OLD_PREFIX}{p}"));
        let result = self.has_result.then(|| SPEC_RESULT.to_string());
        fn_params.iter().cloned().chain(olds).chain(result).collect()
    }
}

/// The spec view of a module: contract-free function MIR, clause predicates, and contracts.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct SpecModule {
    pub mir: MirModule,
    /// Function MIR name -> its contract (only functions with at least one clause).
    pub contracts: BTreeMap<String, MirContract>,
    /// Every kept `law`, in source order.
    pub laws: Vec<MirLaw>,
    /// Qualified base function names that declare at least one `target(...)` override.
    pub target_overridden: BTreeSet<String>,
    /// MIR name -> declared effects of every effectful function (`FIR` 3.2 lowers `alloc`-only ones).
    pub declared_effects: BTreeMap<String, EffectSet>,
}

impl SpecModule {
    #[must_use]
    pub fn contract(&self, function: &str) -> Option<&MirContract> {
        self.contracts.get(function)
    }

    /// Number of `requires` clauses of `function` (0 without a contract).
    #[must_use]
    pub fn requires_count(&self, function: &str) -> u32 {
        self.contract(function).map_or(0, |c| u32::try_from(c.requires.len()).unwrap_or(u32::MAX))
    }

    /// `true` when `FIR` may lower `f`: `effects none`, or `alloc` alone (allocation is not
    /// observable in value semantics; every runtime builtin `FIR` cannot model fails closed).
    #[must_use]
    pub fn fir_pure(&self, f: &crate::mir::MirFunction) -> bool {
        f.pure || self.declared_effects.get(&f.name).is_some_and(|e| e.effects.iter().all(|x| x == "alloc"))
    }
}

/// `true` for the MIR name of a synthesized clause predicate: a law predicate may sit in a
/// namespace (`ns::__sal_law#..`), and a contract predicate embeds its function's qualified
/// name (`__sal_requires#bank::fee#0`), so any `::` segment may carry the prefix (user names
/// never contain `#`).
#[must_use]
pub fn is_spec_predicate(name: &str) -> bool {
    name.split("::").any(|seg| seg.starts_with(SPEC_REQUIRES_PREFIX) || seg.starts_with(SPEC_ENSURES_PREFIX) || seg.starts_with(SPEC_LAW_PREFIX))
}

/// The `SAL-MIR` name of `sig`: monomorphized (namespace-resolved) declarations already carry
/// their qualified name, which `SAL-MIR` keeps verbatim.
fn spec_mir_name(sig: &FnSig) -> String {
    if sig.name.contains("::") { sig.name.clone() } else { qualify(&sig.namespace, &sig.name) }
}

/// `true` when `law` is kept for `entries` (all laws without entries).
fn spec_keeps_law(law: &LawDecl, entries: Option<&[&str]>) -> bool {
    entries.is_none_or(|list| list.contains(&sal_core::qualify_idempotent(&law.namespace, &law.name).as_str()))
}

// @sace-calls as_check_fn
// @sace-calls spec_predicate_fn
// @sace-calls spec_keeps_law
/// `module` with every `law` replaced by its clause predicates (laws not kept for `entries`
/// are dropped), and the side-table of the kept laws.
pub(crate) fn spec_law_predicates(module: &Module, entries: Option<&[&str]>) -> (Module, Vec<MirLaw>) {
    let mut items = Vec::with_capacity(module.items.len());
    let mut laws = Vec::new();
    for item in &module.items {
        let Item::Law(law) = item else {
            items.push(item.clone());
            continue;
        };
        if !spec_keeps_law(law, entries) {
            continue;
        }
        let sig = law.as_check_fn().sig;
        let mut out = MirLaw { name: sal_core::qualify_idempotent(&law.namespace, &law.name), requires: Vec::new(), ensures: Vec::new(), proof: law.proof.clone() };
        let mut lets: Vec<Stmt> = Vec::new();
        for clause in &law.clauses {
            let (e, at, kind, list) = match clause {
                LawClause::Let { name, ty, value, span } => {
                    lets.push(Stmt::Let { mutable: false, name: name.clone(), ty: ty.clone(), value: value.clone(), span: *span });
                    continue;
                }
                LawClause::Requires(e, at) => (e, *at, "req", &mut out.requires),
                LawClause::Ensures(e, at) => (e, *at, "ens", &mut out.ensures),
            };
            let name = format!("{SPEC_LAW_PREFIX}{}#{kind}#{}", law.name, list.len());
            let mut pred = spec_predicate_fn(&sig, name, &sig.params, e.clone(), at);
            pred.body.splice(0..0, lets.iter().cloned());
            list.push(sal_core::qualify_idempotent(&law.namespace, &pred.sig.name));
            items.push(Item::Fn(pred));
        }
        laws.push(out);
    }
    (Module { items }, laws)
}

fn spec_err(function: &str, message: impl Into<String>) -> MirError {
    MirError::Lower { function: function.to_string(), message: message.into() }
}

// @sace-calls spec_lower
/// Lower the spec view of `module` (see module docs), keeping transitive `target(...)` overrides.
///
/// # Errors
/// Returns [`MirError`] if monomorphization, lowering, or verification fails, if a parameter name
/// collides with a synthesized `__old_<p>` / `result`, or for a user `__sal_eq_*` function.
pub fn lower_module_to_spec_mir(module: &Module, entries: Option<&[&str]>) -> Result<SpecModule, MirError> {
    spec_lower(module, entries, false).map(|(spec, _)| spec)
}

// @sace-calls spec_predicate_fn
// @sace-calls spec_strip_old
// @sace-calls spec_mir_name
/// The clause predicates of `f` and its contract (`None` without clauses). The contract key and
/// every predicate name derive from the one `SAL-MIR` name of `f` (`__sal_requires#<fn>#<i>`),
/// so namespaced functions keep their contracts.
fn spec_predicates(f: &FnDecl) -> Result<(Vec<FnDecl>, Option<MirContract>), MirError> {
    let sig = &f.sig;
    let function = spec_mir_name(sig);
    if f.contracts.is_empty() {
        return Ok((Vec::new(), None));
    }
    let edits: Vec<&Param> = sig.params.iter().filter(|p| p.mode == ParamMode::Edit).collect();
    let has_result = sig.ret != TypeExpr::Named("Unit".to_string());
    for p in &sig.params {
        if p.name == SPEC_RESULT || p.name.starts_with(SPEC_OLD_PREFIX) {
            return Err(spec_err(&function, format!("parameter `{}` collides with a contract predicate parameter", p.name)));
        }
    }
    let renames: BTreeMap<String, String> = edits.iter().map(|p| (p.name.clone(), format!("{SPEC_OLD_PREFIX}{}", p.name))).collect();
    let mut ens_params: Vec<Param> = sig.params.clone();
    ens_params.extend(edits.iter().map(|p| Param { name: format!("{SPEC_OLD_PREFIX}{}", p.name), ..(*p).clone() }));
    if has_result {
        ens_params.push(Param { mode: ParamMode::Read, name: SPEC_RESULT.to_string(), ty: sig.ret.clone(), default: None, span: sig.span });
    }
    let mut preds = Vec::new();
    let old_params = edits.iter().map(|p| p.name.clone()).collect();
    let mut contract = MirContract { function: function.clone(), requires: Vec::new(), ensures: Vec::new(), old_params, has_result, old_opaque: false };
    for clause in &f.contracts {
        let (pred, list) = match clause {
            ContractClause::Requires(e, at) => {
                let name = format!("{SPEC_REQUIRES_PREFIX}{function}#{}", contract.requires.len());
                (spec_predicate_fn(sig, name, &sig.params, e.clone(), *at), &mut contract.requires)
            }
            ContractClause::Decreases(..) => continue,
            ContractClause::Ensures(e, at) => {
                let mut e = e.clone();
                spec_strip_old(&mut e, &renames, &mut contract.old_opaque).map_err(|m| spec_err(&function, m))?;
                let name = format!("{SPEC_ENSURES_PREFIX}{function}#{}", contract.ensures.len());
                (spec_predicate_fn(sig, name, &ens_params, e, *at), &mut contract.ensures)
            }
        };
        list.push(spec_mir_name(&pred.sig));
        preds.push(pred);
    }
    Ok((preds, Some(contract)))
}

/// A pure `Bool` predicate `name(params) = body` in the namespace of `of`, declared at `span`
/// (its clause: diagnostics locate the clause, see [`crate::spec_spans`]).
fn spec_predicate_fn(of: &FnSig, name: String, params: &[Param], body: Expr, span: sal_core::ast::Span) -> FnDecl {
    let params = params.iter().map(|p| Param { mode: ParamMode::Read, ..p.clone() }).collect();
    let sig = FnSig {
        name, is_unsafe: false, is_ghost: false, gpu_stage: None, link_name: None, type_params: Vec::new(), params, ret: TypeExpr::Named("Bool".to_string()),
        effects: EffectSet::default(), namespace: of.namespace.clone(), visibility: of.visibility, span,
    };
    FnDecl { sig, export_name: None, contracts: Vec::new(), body: vec![Stmt::Return { value: Some(body), span }], target_overrides: Vec::new() }
}

// @sace-calls spec_rename_vars
// @sace-calls spec_walk_children
// @sace-calls spec_old_scalar
/// Replaces every `old(e)` in `e` by `e` with each `edit` parameter read as its `__old_` copy
/// (`opaque`: set when one `e` is not surely a scalar).
fn spec_strip_old(e: &mut Expr, renames: &BTreeMap<String, String>, opaque: &mut bool) -> Result<(), String> {
    if let Expr::Old { expr: inner, .. } = e {
        let mut inner = std::mem::replace(inner.as_mut(), Expr::BoolLit(false, sal_core::ast::Span::new(0, 0)));
        *opaque |= !spec_old_scalar(&inner);
        spec_rename_vars(&mut inner, renames)?;
        *e = inner;
        return Ok(());
    }
    spec_walk_children(e, &mut |child| spec_strip_old(child, renames, opaque))
}

/// `true` when `old(e)` surely snapshots a scalar (a literal, an operator, or an integer / `Bool`
/// builtin: `old(bytesLength(b))`), never a `Bytes` / `List` handle an in-place update changes.
fn spec_old_scalar(e: &Expr) -> bool {
    use sal_core::builtins::ContainerRole::{B, I};
    match e {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::Unary { .. } | Expr::Binary { .. } => true,
        Expr::Cast { expr, .. } | Expr::UnitWrap { expr, .. } => spec_old_scalar(expr),
        Expr::Call { callee, .. } => sal_core::builtins::lookup_builtin(callee).is_some_and(|b| {
            b.container.is_none_or(|c| matches!(c.ret, I | B))
                && matches!(b.ret, "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32" | "UInt64" | "Bool")
        }),
        _ => false,
    }
}

// @sace-calls spec_walk_children
// @sace-calls spec_check_binders
/// Renames free variables per `renames`; a binder that would shadow a renamed name is rejected
/// (fail closed) rather than risking a capture.
fn spec_rename_vars(e: &mut Expr, renames: &BTreeMap<String, String>) -> Result<(), String> {
    match e {
        Expr::Call { callee, args, .. } if matches!(callee.as_str(), "$spec.forall" | "$spec.exists") => {
            let [lo, hi, pred] = args.as_mut_slice() else { return Err("missing quantifier operands".into()) };
            spec_rename_vars(&mut lo.expr, renames)?;
            spec_rename_vars(&mut hi.expr, renames)?;
            let mut inner = renames.clone();
            if let Some(name) = &pred.name {
                if inner.values().any(|v| v == name) {
                    return Err("quantifier would capture a snapshot parameter".into());
                }
                inner.remove(name);
            }
            spec_rename_vars(&mut pred.expr, &inner)
        }
        Expr::Var(name, _) => {
            if let Some(new) = renames.get(name) {
                name.clone_from(new);
            }
            Ok(())
        }
        Expr::Closure { params, .. } if params.iter().any(|p| renames.contains_key(&p.name)) => {
            Err("a closure parameter inside `old(...)` shadows an `edit` parameter".to_string())
        }
        _ => spec_walk_children(e, &mut |child| spec_rename_vars(child, renames)),
    }
    .and_then(|()| spec_check_binders(e, renames))
}

/// Rejects a `let` / `for` / `match` binder of a renamed name directly inside `e`'s blocks.
fn spec_check_binders(e: &Expr, renames: &BTreeMap<String, String>) -> Result<(), String> {
    use sal_core::ast::AstChild;
    let (mut names, mut stack) = (Vec::new(), Vec::new());
    match e {
        Expr::Match { arms, .. } => {
            for a in arms {
                names.extend(a.pattern.bound_names());
                stack.extend(&a.body);
            }
        }
        Expr::Closure { body, .. } => stack.extend(body),
        _ => e.visit_children(|c| if let AstChild::Block(b) = c { stack.extend(b); }),
    }
    while let Some(stmt) = stack.pop() {
        match stmt {
            Stmt::Let { name, .. } | Stmt::ForRange { var: name, .. } | Stmt::ForEach { var: name, .. } => {
                names.push(name.clone());
            }
            Stmt::Match { arms, .. } => for a in arms {
                names.extend(a.pattern.bound_names());
            },
            _ => {}
        }
        stmt.visit_children(|c| if let AstChild::Block(b) = c { stack.extend(b); });
    }
    match names.iter().find(|n| renames.contains_key(*n)) {
        Some(n) => Err(format!("a binding of `{n}` inside `old(...)` shadows an `edit` parameter")),
        None => Ok(()),
    }
}

// @sace-calls spec_walk_stmt
/// Applies `f` to every direct sub-expression of `e` (including those inside its blocks).
fn spec_walk_children(e: &mut Expr, f: &mut dyn FnMut(&mut Expr) -> Result<(), String>) -> Result<(), String> {
    match e {
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::FieldAccess { base: expr, .. }
        | Expr::Try { expr, .. } | Expr::Old { expr, .. } => f(expr),
        Expr::Binary { lhs, rhs, .. } => f(lhs).and_then(|()| f(rhs)),
        Expr::Unsafe { body, .. } => body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f)),
        Expr::Call { args, .. } => args.iter_mut().try_for_each(|a| f(&mut a.expr)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => f(receiver).and_then(|()| args.iter_mut().try_for_each(|a| f(&mut a.expr))),
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => f(cond).and_then(|()| then_body.iter_mut().chain(else_body.iter_mut()).try_for_each(|s| spec_walk_stmt(s, f))),
        Expr::Match { scrutinee, arms, .. } => f(scrutinee).and_then(|()| arms.iter_mut().flat_map(|a| a.body.iter_mut()).try_for_each(|s| spec_walk_stmt(s, f))),
        Expr::ArrayLit { elements, .. } => elements.iter_mut().try_for_each(f),
        Expr::Closure { body, .. } => body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f)),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => Ok(()),
    }
}

/// Applies `f` to every expression directly inside `stmt` (recursing into nested blocks).
fn spec_walk_stmt(stmt: &mut Stmt, f: &mut dyn FnMut(&mut Expr) -> Result<(), String>) -> Result<(), String> {
    match stmt {
        Stmt::Let { value, .. } => f(value),
        Stmt::Assign { target, value, .. } => f(target).and_then(|()| f(value)),
        Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => f(cond)
            .and_then(|()| then_body.iter_mut().chain(else_body.iter_mut()).try_for_each(|s| spec_walk_stmt(s, f))),
        Stmt::While { cond: e, body, .. } | Stmt::ForEach { iter: e, body, .. } => {
            f(e).and_then(|()| body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f)))
        }
        Stmt::ForRange { start, end, body, .. } => f(start).and_then(|()| f(end)).and_then(|()| body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f))),
        Stmt::Match { scrutinee, arms, .. } => f(scrutinee)
            .and_then(|()| arms.iter_mut().flat_map(|a| a.body.iter_mut()).try_for_each(|s| spec_walk_stmt(s, f))),
        Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => f(e),
        Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f)),
        Stmt::Fiber(fiber) => fiber.arms.iter_mut().try_for_each(|a| {
            a.args.iter_mut().try_for_each(|arg| f(&mut arg.expr)).and_then(|()| a.body.iter_mut().try_for_each(|s| spec_walk_stmt(s, f)))
        }),
        Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => Ok(()),
    }
}

// @sace-calls monomorphize_module
// @sace-calls spec_predicates
// @sace-calls spec_law_predicates
// @sace-calls propagate_refined_contracts
// @sace-calls propagate_law_refined_contracts
// @sace-calls lower_module_to_mir_spanned
// @sace-calls index_spec_overrides
// @sace-calls resolve_spec_entries
// @sace-calls spec_reachable_fixpoint
// @sace-calls user_eq_helper
// @sace-calls spec_record_spans
/// [`lower_module_to_spec_mir`]; `spanned` also records the diagnostic-only spans of [`crate::spec_spans`].
pub(crate) fn spec_lower(module: &Module, entries: Option<&[&str]>, spanned: bool) -> Result<(SpecModule, Option<crate::spec_spans::SpecSpans>), MirError> {
    if let Some(name) = crate::mir::origin::user_eq_helper(module) { return Err(spec_err(name, "a user function named like a synthesized structural `==` helper (`__sal_eq_*`) would be verified as derived equality: rename it")); }
    let expanded = sal_core::expand_module_target_overrides_for_spec_cow(module);
    let idx = crate::spec_reach::index_spec_overrides(module, expanded.as_ref());
    let resolved = entries.map(|list| crate::spec_reach::resolve_spec_entries(&idx, list)).transpose()?;
    let law_filter: Option<Vec<&str>> = resolved.as_ref().map(|(_, ls)| ls.iter().map(String::as_str).collect());
    let law_module = crate::refined::propagate_law_refined_contracts(expanded.as_ref());
    let (module, laws) = spec_law_predicates(law_module.as_ref(), law_filter.as_deref());
    let reachable: Option<BTreeSet<String>> = resolved.as_ref().map(|(fns, _)| crate::spec_reach::spec_reachable_fixpoint(&module, fns, &laws, &idx.overrides_of)).transpose()?;
    let mono = crate::mono::monomorphize_module(&module).map_err(|e| spec_err("<monomorphize>", e.to_string()))?;
    let mono = crate::refined::propagate_refined_contracts(&mono).into_owned();
    let mut items = Vec::with_capacity(mono.items.len());
    let mut contracts = BTreeMap::new();
    let mut declared_effects = BTreeMap::new();
    for item in mono.items {
        match item {
            Item::Fn(mut f) => {
                if !f.sig.effects.is_pure() { declared_effects.insert(spec_mir_name(&f.sig), f.sig.effects.clone()); }
                let (preds, contract) = spec_predicates(&f)?;
                f.contracts.clear();
                items.push(Item::Fn(f));
                items.extend(preds.into_iter().map(Item::Fn));
                if let Some(c) = contract { contracts.insert(c.function.clone(), c); }
            }
            Item::Test(_) => {}
            other => items.push(other),
        }
    }
    let roots: Option<Vec<String>> = reachable.map(|keep| {
        let preds = contracts.values().filter(|c| keep.contains(&c.function)).flat_map(|c| c.requires.iter().chain(&c.ensures));
        keep.iter().cloned().chain(preds.cloned()).collect()
    });
    let root_refs: Option<Vec<&str>> = roots.as_ref().map(|r| r.iter().map(String::as_str).collect());
    let pred_module = Module { items };
    let mir = crate::mir::lower_module_to_mir_spanned(&pred_module, root_refs.as_deref(), None, false)?;
    contracts.retain(|name, _| mir.function(name).is_some());
    let fn_preds = contracts.values().map(|c| (&c.function, "contract", c.requires.iter().chain(&c.ensures)));
    for (owner, what, mut preds) in fn_preds.chain(laws.iter().map(|l| (&l.name, "law", l.requires.iter().chain(&l.ensures)))) {
        if let Some(m) = preds.find(|p| mir.function(p).is_none()) { return Err(spec_err(owner, format!("{what} predicate `{m}` was not lowered"))); }
    }
    let spans = spanned.then(|| crate::spec_spans::spec_record_spans(&pred_module, root_refs.as_deref(), &mir));
    Ok((SpecModule { mir, contracts, laws, target_overridden: idx.target_overridden, declared_effects }, spans))
}
