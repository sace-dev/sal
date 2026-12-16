//! Structural and type verifier for `SAL-MIR`.
//!
//! Runs automatically after AST lowering and after MIR optimization so every backend
//! receives a well-formed, scope-safe, type-consistent module.

use super::intrinsics::is_index_type;
use super::layout::checked_type_size;
use super::secret_scrub::scrub_plan;
use super::verify_expr::verify_expr;
use super::verify_own::{verify_special_type, verify_view_escape};
use super::{
    MirArm, MirError, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirPattern, MirPlace, MirStmt, MirType,
    extern_symbol, mangle_symbol,
};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};
type VerifiedDecls<'a> = (BTreeMap<&'a str, &'a MirFunction>, BTreeMap<&'a str, &'a MirExtern>);

mod secret_exits;

pub(super) fn verr(scope: &str, msg: impl Into<String>) -> MirError {
    MirError::Verify { scope: scope.to_string(), message: msg.into() }
}

// @sace-calls verr
// @sace-calls verify_special_type
// @sace-calls checked_type_size
pub(super) fn verify_type(module: &MirModule, ty: &MirType, scope: &str) -> Result<(), MirError> {
    match ty {
        MirType::Record(n) if !module.records.contains_key(n) => Err(verr(scope, format!("unknown record `{n}`"))),
        MirType::Choice(n) if !module.choices.contains_key(n) => Err(verr(scope, format!("unknown choice `{n}`"))),
        MirType::Array(_, 0) => Err(verr(scope, format!("zero-length array type {ty:?}"))),
        // Bare, nested and `Own`-boxed arrays in signatures and locals obey the aggregate limit.
        MirType::Array(elem, _) => {
            checked_type_size(module, ty, scope)?;
            verify_type(module, elem, scope)
        }
        _ => verify_special_type(module, ty, scope),
    }
}

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_native_symbols
fn verify_decls(module: &MirModule) -> Result<VerifiedDecls<'_>, MirError> {
    for (key, rec) in &module.records {
        if key != &rec.name || module.choices.contains_key(key) {
            return Err(verr("<module>", format!("invalid or duplicate record `{key}`")));
        }
        let mut fields = BTreeSet::new();
        for f in &rec.fields {
            if !fields.insert(f.name.as_str()) {
                return Err(verr(key, format!("duplicate field `{}` in `{key}`", f.name)));
            }
            verify_type(module, &f.ty, key)?;
        }
    }
    for (key, ch) in &module.choices {
        if key != &ch.name {
            return Err(verr("<module>", format!("choice key `{key}` mismatches `{}`", ch.name)));
        }
        let (mut names, mut tags) = (BTreeSet::new(), BTreeSet::new());
        for v in &ch.variants {
            if !names.insert(v.name.as_str()) || !tags.insert(v.tag) {
                return Err(verr(key, format!("duplicate variant `{}` or tag {} in `{key}`", v.name, v.tag)));
            }
            let mut fields = BTreeSet::new();
            for f in &v.fields {
                if !fields.insert(f.name.as_str()) {
                    return Err(verr(key, format!("duplicate field `{}` in `{}`", f.name, v.name)));
                }
                verify_type(module, &f.ty, key)?;
            }
        }
    }
    let (mut fns, mut exts) = (BTreeMap::new(), BTreeMap::new());
    for f in &module.functions {
        if fns.insert(f.name.as_str(), f).is_some() {
            return Err(verr("<module>", format!("duplicate function `{}`", f.name)));
        }
    }
    for ext in &module.externs {
        if exts.insert(ext.name.as_str(), ext).is_some() || fns.contains_key(ext.name.as_str()) {
            return Err(verr("<module>", format!("duplicate callable `{}`", ext.name)));
        }
        let mut params = BTreeSet::new();
        for p in &ext.params {
            if !params.insert(p.name.as_str()) {
                return Err(verr(&ext.name, format!("duplicate parameter `{}`", p.name)));
            }
            verify_type(module, &p.ty, &ext.name)?;
        }
        verify_type(module, &ext.ret, &ext.name)?;
    }
    verify_native_symbols(module)?;
    Ok((fns, exts))
}

// @sace-calls verr
// @sace-calls mangle_symbol
// @sace-calls extern_symbol
/// Every emitted native symbol is unambiguous: an `extern` (linked by its bare C name, so
/// `ffi::puts` is `puts`) never shadows a SAL function, and two externs sharing one C symbol
/// must declare the same signature.
fn verify_native_symbols(module: &MirModule) -> Result<(), MirError> {
    if module.externs.is_empty() {
        return Ok(());
    }
    let fns: BTreeMap<String, &str> = module.functions.iter().map(|f| (mangle_symbol(&f.name), f.name.as_str())).collect();
    let mut exts: BTreeMap<&str, &MirExtern> = BTreeMap::new();
    for ext in &module.externs {
        let symbol = extern_symbol(&ext.name);
        if let Some(owner) = fns.get(symbol) {
            return Err(verr("<module>", format!("extern `{}` links as native symbol `{symbol}`, colliding with function `{owner}`", ext.name)));
        }
        let same_sig = |prev: &MirExtern| {
            prev.ret == ext.ret && prev.params.len() == ext.params.len()
                && prev.params.iter().zip(&ext.params).all(|(a, b)| a.ty == b.ty && a.mode == b.mode)
        };
        match exts.get(symbol) {
            Some(prev) if !same_sig(prev) => {
                return Err(verr("<module>", format!("externs `{}` and `{}` both link as native symbol `{symbol}` with different signatures", prev.name, ext.name)));
            }
            Some(_) => {}
            None => {
                exts.insert(symbol, ext);
            }
        }
    }
    Ok(())
}

/// Which pipeline stage a module is verified at (the runtime symbols it may call).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirVerifyStage {
    /// Lowered / optimized MIR: `Runtime` calls name `BUILTIN_SPECS` symbols only.
    Base,
    /// Native MIR after `apply_direct_ownership` + `insert_scope_releases`: `RT_MANIFEST`
    /// `DirectOwn` twins and `sal_rt_handle_release` are accepted as well.
    NativeOwned,
}

/// Structurally verify a `SAL-MIR` module for name uniqueness, type existence, local scoping,
/// expression/statement type consistency, call targets, and non-`Unit` control-flow termination.
///
/// # Errors
/// Returns [`MirError::Verify`] on the first structural or type invariant violation found.
// @sace-calls verify_mir_at
pub fn verify_mir(module: &MirModule) -> Result<(), MirError> {
    verify_mir_at(module, MirVerifyStage::Base)
}

/// [`verify_mir`] of native post-ownership MIR ([`MirVerifyStage::NativeOwned`]), secret exit
/// paths of the scope-release statements and parked `$rv` returns included.
///
/// # Errors
/// Returns [`MirError::Verify`] on the first invariant violation found.
// @sace-calls verify_mir_at
pub fn verify_mir_native(module: &MirModule) -> Result<(), MirError> {
    verify_mir_at(module, MirVerifyStage::NativeOwned)
}

/// [`verify_mir`] at pipeline `stage`.
///
/// # Errors
/// Returns [`MirError::Verify`] on the first invariant violation found.
// @sace-calls verify_decls
// @sace-calls verify_function
pub fn verify_mir_at(module: &MirModule, stage: MirVerifyStage) -> Result<(), MirError> {
    let (fns, externs) = verify_decls(module)?;
    for res in sal_core::parallel::par_map(&module.functions, 32, |func| verify_function(module, func, &fns, &externs, stage)) {
        res?;
    }
    Ok(())
}

/// `true` if `arms` cover every value of `ty` (a wildcard, both `Bool`s, or every tag of a
/// non-empty choice): the single match-exhaustiveness rule of every MIR pass.
#[must_use]
pub fn mir_match_exhaustive(module: &MirModule, ty: &MirType, arms: &[MirArm]) -> bool {
    let has = |p: &MirPattern| arms.iter().any(|a| a.pattern == *p);
    if has(&MirPattern::Wildcard) {
        return true;
    }
    match ty {
        MirType::Bool => has(&MirPattern::Bool(true)) && has(&MirPattern::Bool(false)),
        MirType::Choice(name) => module.choices.get(name).is_some_and(|c| {
            let tags: BTreeSet<i64> = arms.iter().filter_map(|a| match a.pattern { MirPattern::Variant { tag, .. } => Some(tag), _ => None }).collect();
            !c.variants.is_empty() && c.variants.iter().all(|v| tags.contains(&v.tag))
        }),
        _ => false,
    }
}

pub(super) struct FnCtx<'a> {
    pub module: &'a MirModule,
    pub func: &'a MirFunction,
    pub fns: &'a BTreeMap<&'a str, &'a MirFunction>,
    pub externs: &'a BTreeMap<&'a str, &'a MirExtern>,
    pub scopes: Vec<BTreeMap<String, MirType>>,
    pub stage: MirVerifyStage,
    /// Enclosing `While` / `ForRange` depth (`Break` / `Continue` need one).
    loops: u32,
    /// In-scope `ForRange` induction variables with their scope depth: read-only, since the
    /// backends step them with no-wrap (`nsw` / `nuw`) adds that assume `var < end`.
    inductions: Vec<(String, usize)>,
}

// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_block
// @sace-calls block_returns_or_traps
// @sace-calls verify_secret_exits
fn verify_function(
    module: &MirModule,
    func: &MirFunction,
    fns: &BTreeMap<&str, &MirFunction>,
    externs: &BTreeMap<&str, &MirExtern>,
    stage: MirVerifyStage,
) -> Result<(), MirError> {
    verify_type(module, &func.ret, &func.name)?;
    let (mut root, mut modes) = (BTreeMap::new(), BTreeMap::new());
    for p in &func.params {
        verify_type(module, &p.ty, &func.name)?;
        if root.insert(p.name.clone(), p.ty.clone()).is_some() {
            return Err(verr(&func.name, format!("duplicate parameter `{}`", p.name)));
        }
        modes.insert(p.name.as_str(), p.mode);
    }
    for kept in &func.keep_decimals {
        if modes.get(kept.as_str()) != Some(&ParamMode::Edit) {
            return Err(verr(&func.name, format!("`keep_decimals` `{kept}` is not an `edit` param")));
        }
    }
    let mut ctx = FnCtx { module, func, fns, externs, scopes: vec![root], stage, loops: 0, inductions: Vec::new() };
    verify_block(&mut ctx, &func.body)?;
    if func.ret != MirType::Unit && !block_returns_or_traps(&func.body, module) {
        return Err(verr(&func.name, format!("non-Unit function ({:?}) may fall through", func.ret)));
    }
    secret_exits::verify_secret_exits(module, func)
}

// @sace-calls verify_stmt
fn verify_block(ctx: &mut FnCtx<'_>, stmts: &[MirStmt]) -> Result<(), MirError> {
    ctx.scopes.push(BTreeMap::new());
    let mut res = Ok(());
    for stmt in stmts {
        if let Err(err) = verify_stmt(ctx, stmt) {
            res = Err(err);
            break;
        }
    }
    ctx.scopes.pop();
    res
}

// @sace-calls is_index_type
// @sace-calls verr
// @sace-calls verify_type
// @sace-calls verify_expr
// @sace-calls verify_place
// @sace-calls verify_block
// @sace-calls verify_loop
// @sace-calls verify_view_escape
// @sace-calls is_trap_code
// @sace-calls scrub_plan
// @sace-calls place_qual
/// One statement; value types match their slots exactly.
fn verify_stmt(ctx: &mut FnCtx<'_>, stmt: &MirStmt) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match stmt {
        MirStmt::Let { name, ty, value } => {
            verify_type(ctx.module, ty, scope)?;
            verify_expr(ctx, value)?;
            if value.ty != *ty {
                return Err(verr(scope, format!("let `{name}` expects {ty:?}, got {:?}", value.ty)));
            }
            if let Some(s) = ctx.scopes.last_mut() { s.insert(name.clone(), ty.clone()); }
        }
        MirStmt::Assign { place, value } => {
            verify_place(ctx, place)?;
            verify_expr(ctx, value)?;
            verify_view_escape(ctx, Some(&place.local), value)?;
            if value.ty != place.ty {
                return Err(verr(scope, format!("assign `{}` expects {:?}, got {:?}", place.local, place.ty, value.ty)));
            }
        }
        MirStmt::If { cond, then_body, else_body } => {
            verify_expr(ctx, cond)?;
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`if` cond must be Bool, got {:?}", cond.ty))); }
            verify_block(ctx, then_body)?;
            verify_block(ctx, else_body)?;
        }
        MirStmt::While { .. } | MirStmt::ForRange { .. } => verify_loop(ctx, stmt)?,
        MirStmt::Break | MirStmt::Continue if ctx.loops == 0 => {
            return Err(verr(scope, "`break` / `continue` outside of a loop"));
        }
        MirStmt::Break | MirStmt::Continue => {}
        MirStmt::ArraySet { place, index, value } => {
            verify_place(ctx, place)?;
            verify_expr(ctx, index)?;
            verify_expr(ctx, value)?;
            let (MirType::Array(elem, _) | MirType::Slice(elem)) = &place.ty else { return Err(verr(scope, format!("`array_set` on non-array {:?}", place.ty))); };
            if !is_index_type(&index.ty) || value.ty != **elem {
                return Err(verr(scope, format!("`array_set` index {:?} / value {:?} invalid for {:?}", index.ty, value.ty, place.ty)));
            }
        }
        MirStmt::Match { scrutinee, arms } => {
            verify_expr(ctx, scrutinee)?;
            for arm in arms {
                let mut arm_scope = BTreeMap::new();
                match &arm.pattern {
                    MirPattern::Wildcard => {}
                    MirPattern::Bool(_) if scrutinee.ty == MirType::Bool => {}
                    MirPattern::Int(_) if matches!(scrutinee.ty, MirType::Int(_)) => {}
                    MirPattern::Bool(_) | MirPattern::Int(_) => return Err(verr(scope, format!("pattern mismatches {:?}", scrutinee.ty))),
                    MirPattern::Variant { name, tag, bindings } => {
                        let MirType::Choice(cn) = &scrutinee.ty else { return Err(verr(scope, format!("variant `{name}` on {:?}", scrutinee.ty))); };
                        let Some(v) = ctx.module.choices.get(cn).and_then(|c| c.variants.iter().find(|v| v.name == *name && v.tag == *tag)) else {
                            return Err(verr(scope, format!("unknown variant `{name}` (tag {tag}) on `{cn}`")));
                        };
                        for b in bindings {
                            verify_type(ctx.module, &b.ty, scope)?;
                            let Some(f) = v.fields.iter().find(|f| f.name == b.field) else {
                                return Err(verr(scope, format!("variant `{name}` has no field `{}`", b.field)));
                            };
                            if b.ty != f.ty || arm_scope.insert(b.local.clone(), b.ty.clone()).is_some() {
                                return Err(verr(scope, format!("invalid binding `{}` in `{name}`", b.local)));
                            }
                        }
                    }
                }
                ctx.scopes.push(arm_scope);
                let res = verify_block(ctx, &arm.body);
                ctx.scopes.pop();
                res?;
            }
        }
        MirStmt::TrapIf { cond, code } => {
            verify_expr(ctx, cond)?;
            if !super::is_trap_code(*code) { return Err(verr(scope, format!("unknown `trap_if` code {code}"))); }
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`trap_if` cond must be Bool, got {:?}", cond.ty))); }
        }
        MirStmt::Return(Some(val)) => {
            verify_expr(ctx, val)?;
            verify_view_escape(ctx, None, val)?;
            if val.ty != ctx.func.ret { return Err(verr(scope, format!("return expects {:?}, got {:?}", ctx.func.ret, val.ty))); }
        }
        MirStmt::Return(None) if ctx.func.ret != MirType::Unit => {
            return Err(verr(scope, format!("bare return in non-Unit function ({:?})", ctx.func.ret)));
        }
        MirStmt::Return(None) => {}
        MirStmt::Expr(e) => verify_expr(ctx, e)?,
        MirStmt::Drop(place) => {
            verify_place(ctx, place)?;
            let qual = ctx.module.scrubs.place_qual(&ctx.func.name, &place.local, &place.fields);
            if !ctx.module.needs_drop(&place.ty) && scrub_plan(ctx.module, &place.ty, qual).is_none() {
                return Err(verr(scope, format!("`drop` of `{}` without `Own` boxes or secret storage ({:?})", place.local, place.ty)));
            }
        }
    }
    Ok(())
}

// @sace-calls verify_expr
// @sace-calls verify_block
/// `While` (Bool condition) and `ForRange` (bounds share one `Int(w)`; `var` scoped to the body).
fn verify_loop(ctx: &mut FnCtx<'_>, stmt: &MirStmt) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    let (body, var) = match stmt {
        MirStmt::While { cond, body } => {
            verify_expr(ctx, cond)?;
            if cond.ty != MirType::Bool { return Err(verr(scope, format!("`while` cond must be Bool, got {:?}", cond.ty))); }
            (body, None)
        }
        MirStmt::ForRange { var, ty, start, end, body } => {
            verify_expr(ctx, start)?;
            verify_expr(ctx, end)?;
            if !matches!(ty, MirType::Int(_)) || start.ty != *ty || end.ty != *ty {
                return Err(verr(scope, format!("`for` bounds must share one Int type: {ty:?}, {:?}, {:?}", start.ty, end.ty)));
            }
            (body, Some((var.clone(), ty.clone())))
        }
        _ => return Err(verr(scope, "expected a loop")),
    };
    let induction = var.as_ref().map(|(name, _)| (name.clone(), ctx.scopes.len()));
    ctx.scopes.push(var.into_iter().collect());
    ctx.inductions.extend(induction.clone());
    ctx.loops += 1;
    let res = verify_block(ctx, body);
    ctx.loops -= 1;
    if induction.is_some() {
        ctx.inductions.pop();
    }
    ctx.scopes.pop();
    res
}

// @sace-calls verr
// @sace-calls verify_type
/// A written place (`Assign`, `ArraySet`, `edit` argument): in scope, typed, never an induction variable.
pub(super) fn verify_place(ctx: &FnCtx<'_>, place: &MirPlace) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    verify_type(ctx.module, &place.ty, scope)?;
    let Some(depth) = ctx.scopes.iter().rposition(|s| s.contains_key(&place.local)) else {
        return Err(verr(scope, format!("dangling local `{}` in place", place.local)));
    };
    if ctx.inductions.iter().any(|(name, d)| *name == place.local && *d == depth) {
        return Err(verr(scope, format!("`for` induction variable `{}` is read-only", place.local)));
    }
    let Some(mut cur) = ctx.scopes.get(depth).and_then(|s| s.get(&place.local)) else {
        return Err(verr(scope, format!("dangling local `{}` in place", place.local)));
    };
    for field in &place.fields {
        let Some(f) = ctx.module.record_field(cur, field) else {
            return Err(verr(scope, format!("place `{}` has no field `.{field}` on {cur:?}", place.local)));
        };
        cur = &f.ty;
    }
    if *cur != place.ty {
        return Err(verr(scope, format!("place `{}` resolved {cur:?}, annotated {:?}", place.local, place.ty)));
    }
    Ok(())
}

// @sace-calls mir_match_exhaustive
fn block_returns_or_traps(stmts: &[MirStmt], module: &MirModule) -> bool {
    stmts.iter().any(|stmt| match stmt {
        MirStmt::Return(_) | MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Bool(true), .. }, .. } => true,
        MirStmt::If { cond, then_body, else_body } => match cond.kind {
            MirExprKind::Bool(true) => block_returns_or_traps(then_body, module),
            MirExprKind::Bool(false) => block_returns_or_traps(else_body, module),
            _ => block_returns_or_traps(then_body, module) && block_returns_or_traps(else_body, module),
        },
        MirStmt::Match { scrutinee, arms } => {
            mir_match_exhaustive(module, &scrutinee.ty, arms) && arms.iter().all(|a| block_returns_or_traps(&a.body, module))
        }
        _ => false,
    })
}
