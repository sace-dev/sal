//! Whole-program defunctionalization of first-class `Fn` values (Mode B).
//!
//! Every concrete `Fn` type `S` that is lowered becomes the choice `__sal_fn_<S>` (a
//! *family*) with one variant `__sal_fn_<S>__C<n>` per closure literal and
//! `__sal_fn_<S>__F<name>` per top-level function used as a value of type `S`; a variant's
//! payload is the closure's captures. A family is keyed on the erased ABI of `S` (its
//! parameter modes and types and its result): effects and `Fn` -> `FnOnce` widening are static
//! properties the checker already verified, so a `Fn(Int) returns Int` value passed where an
//! `[io] Fn(Int) returns Int` or a `FnOnce(Int) returns Int` is expected is the very same value.
//! A call through a value of type `S` becomes `__sal_apply_<S>(value, args...)`, a `match`
//! dispatching each variant to its lifted function with the payload as leading arguments, and
//! a call consuming a single-use `FnOnce` local becomes `__sal_apply_once_<S>(take value,
//! args...)`, which moves the payload instead of copying it. A dispatcher's effects are the
//! union of its variants' effects. Families are only complete once every body is rewritten,
//! so their declarations are emitted by [`Mono::finalize_closures`] after the worklist drains;
//! a family no closure is ever built for gets the payload-free variant `__sal_fn_<S>__Empty`,
//! so no backend ever sees a choice without variants, and its dispatcher (a call through a value
//! only an unreachable path could hold, e.g. `Some(f)` of an `Option` that is only ever `None`)
//! has the one `__Empty` arm, which traps.

use super::build::{arm, boolean, call, call_args, match_stmt, named, ret, value, var, variant};
use super::closures::{Capture, Lifted};
use super::expr::{FnCx, Typed};
use super::mangle::{canon, name_part, variant_name};
use super::{Mono, MonoError, MonoResult};
use sal_core::ast::{
    CallArg, ChoiceDecl, ChoiceVariant, EffectSet, Expr, Field, FnDecl, FnSig, Item, MatchArm, Param, ParamMode, Span,
    TypeExpr, Visibility,
};

/// One variant of a family: the lifted function it dispatches to, its captured payload and
/// the effects of calling it.
#[derive(Debug, Clone)]
pub(crate) struct Variant {
    name: String,
    target: String,
    captures: Vec<Capture>,
    effects: EffectSet,
}

/// The defunctionalized form of one erased `Fn` type.
#[derive(Debug, Clone)]
pub(crate) struct Family {
    sig: TypeExpr,
    variants: Vec<Variant>,
    /// The borrowing dispatcher's name, once a dynamic call needs it.
    apply: Option<String>,
    /// The moving (`FnOnce`) dispatcher's name, once a consuming call needs it.
    apply_once: Option<String>,
    emitted: bool,
    /// Dispatchers already emitted.
    done: Vec<String>,
}

/// `ty` with a top-level `Fn` type's effects and single-use flag erased (its ABI).
// @sace-calls canon
pub(crate) fn erase(ty: &TypeExpr) -> TypeExpr {
    match canon(ty) {
        TypeExpr::Fn { params, ret, .. } => TypeExpr::Fn { params, ret, effects: Box::new(EffectSet::none()), once: false, contracts: Box::default() },
        other => other,
    }
}

/// `__sal_<kind>_F0...`: the family (`fn`) or dispatcher (`apply`, `apply_once`) name of `sig`.
// @sace-calls erase
// @sace-calls name_part
fn family_name(kind: &str, sig: &TypeExpr) -> String {
    format!("__sal_{kind}_{}", name_part(&erase(sig)))
}

/// True when a payload field of type `ty` holds the erased `Fn` type `sig` by value (a
/// self-referential choice): directly, or inside a generic value or an array. A `Fn` type of
/// another ABI is another choice, and `Own<T>` is a heap indirection that breaks the cycle.
// @sace-calls erase
fn mentions(ty: &TypeExpr, sig: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_) => false,
        TypeExpr::Generic { name, .. } if name == "Own" => false,
        TypeExpr::Generic { args, .. } => args.iter().any(|a| mentions(a, sig)),
        TypeExpr::Array { elem, .. } => mentions(elem, sig),
        TypeExpr::Fn { .. } => erase(ty) == *sig,
    }
}

/// The one arm of the dispatcher `apply` of a family no value is ever built for, so never
/// reached: `case __sal_fn_<S>__Empty` traps with `assert(false)`. A non-`Unit` dispatcher then
/// returns its own self-call (never evaluated): a value of the result type for every type, so
/// `verify_mir` sees no fallthrough without a default value having to be built.
// @sace-calls arm
// @sace-calls boolean
// @sace-calls call
// @sace-calls call_args
// @sace-calls ret
// @sace-calls value
// @sace-calls var
// @sace-calls variant
// @sace-calls variant_name
fn empty_arm(family: &str, apply: &str, fn_mode: ParamMode, forward: &[CallArg], is_unit: bool) -> MatchArm {
    let mut body = vec![value(call("assert", vec![boolean(false)]))];
    if !is_unit {
        let mut args = vec![CallArg { mode: fn_mode, name: None, expr: var("__sal_fn"), span: Span::default() }];
        args.extend(forward.iter().cloned());
        body.push(ret(call_args(apply, args, Span::default())));
    }
    arm(variant(&variant_name(family, "Empty"), Vec::new()), body)
}

impl Mono {
    /// `__sal_fn_<S>`: the choice of every closure / function value of `Fn` type `sig`.
    // @sace-calls erase
    // @sace-calls family_name
    // @sace-calls hygienic
    // @sace-calls register
    pub(crate) fn fn_family(&mut self, sig: &TypeExpr) -> MonoResult<String> {
        let sig = erase(sig);
        let name = self.hygienic(family_name("fn", &sig));
        if !self.closures.families.contains_key(&name) {
            self.register(&name)?;
            let family = Family { sig, variants: Vec::new(), apply: None, apply_once: None, emitted: false, done: Vec::new() };
            self.closures.families.insert(name.clone(), family);
        }
        Ok(name)
    }

    /// `__sal_apply_<S>` (or, for a consuming call, `__sal_apply_once_<S>`): the dispatcher of
    /// dynamic calls through values of `Fn` type `sig`.
    // @sace-calls family_name
    // @sace-calls fn_family
    // @sace-calls hygienic
    // @sace-calls register
    pub(crate) fn fn_apply(&mut self, sig: &TypeExpr, once: bool) -> MonoResult<String> {
        let family = self.fn_family(sig)?;
        let existing = self.closures.families.get(&family).and_then(|f| if once { f.apply_once.clone() } else { f.apply.clone() });
        if let Some(apply) = existing {
            return Ok(apply);
        }
        let apply = self.hygienic(family_name(if once { "apply_once" } else { "apply" }, sig));
        self.register(&apply)?;
        if let Some(f) = self.closures.families.get_mut(&family) {
            *(if once { &mut f.apply_once } else { &mut f.apply }) = Some(apply.clone());
        }
        Ok(apply)
    }

    /// Adds `lifted` as a variant of `family` (once) and returns the variant's name.
    // @sace-calls mentions
    // @sace-calls variant_name
    fn fn_variant(&mut self, family: &str, lifted: &Lifted) -> MonoResult<String> {
        let name = variant_name(family, &lifted.id);
        let f = self.closures.families.get_mut(family).ok_or_else(|| MonoError::ty(family, "unknown closure family"))?;
        if let Some(c) = lifted.captures.iter().find(|c| mentions(&c.ty, &f.sig)) {
            return Err(MonoError::ty(&lifted.target, format!("a closure capturing `{}` of its own type `{}` is not supported yet", c.name, f.sig)));
        }
        if f.emitted {
            return Err(MonoError::ty(family, "closure family extended after it was emitted"));
        }
        if !f.variants.iter().any(|v| v.name == name) {
            let effects = match &lifted.sig {
                TypeExpr::Fn { effects, .. } => (**effects).clone(),
                _ => EffectSet::none(),
            };
            f.variants.push(Variant { name: name.clone(), target: lifted.target.clone(), captures: lifted.captures.clone(), effects });
        }
        Ok(name)
    }

    /// Emits every closure family not emitted yet and every dispatcher requested since; `false`
    /// when none was pending. Lowering payload types may queue more work.
    // @sace-calls apply_decl
    // @sace-calls family_choice
    pub(crate) fn finalize_closures(&mut self) -> MonoResult<bool> {
        let names: Vec<String> = self.closures.families.keys().cloned().collect();
        let mut progressed = false;
        for name in &names {
            let Some(family) = self.closures.families.get_mut(name) else { continue };
            let new_choice = !family.emitted;
            family.emitted = true;
            let pending: Vec<(String, bool)> = [(family.apply.clone(), false), (family.apply_once.clone(), true)]
                .into_iter()
                .filter_map(|(apply, once)| apply.filter(|a| !family.done.contains(a)).map(|a| (a, once)))
                .collect();
            family.done.extend(pending.iter().map(|(a, _)| a.clone()));
            let family = family.clone();
            if new_choice {
                let choice = self.family_choice(name, &family)?;
                self.generated.push(Item::Choice(choice));
            }
            for (apply, once) in &pending {
                let decl = self.apply_decl(name, apply, &family, *once)?;
                self.generated.push(Item::Fn(decl));
            }
            progressed |= new_choice || !pending.is_empty();
        }
        Ok(progressed)
    }

    /// `choice __sal_fn_<S>`: one variant per closure / function value, each carrying its
    /// captures; `__sal_fn_<S>__Empty` when no value of the family is ever built.
    // @sace-calls lower_ty
    // @sace-calls variant_name
    fn family_choice(&mut self, name: &str, family: &Family) -> MonoResult<ChoiceDecl> {
        let span = Span::default();
        let mut variants = Vec::with_capacity(family.variants.len().max(1));
        for v in &family.variants {
            let mut fields = Vec::with_capacity(v.captures.len());
            for c in &v.captures {
                fields.push(Field { name: c.name.clone(), ty: self.lower_ty(&c.ty)?, is_private: false, is_ghost: false, span });
            }
            variants.push(ChoiceVariant { name: v.name.clone(), fields, span });
        }
        if variants.is_empty() {
            variants.push(ChoiceVariant { name: variant_name(name, "Empty"), fields: Vec::new(), span });
        }
        Ok(ChoiceDecl { name: name.to_string(), is_ghost: false, type_params: Vec::new(), variants, namespace: Vec::new(), visibility: Visibility::Public, span })
    }

    /// `function __sal_apply_<S>(__sal_fn: __sal_fn_<S>, <params...>) returns <ret>` (with
    /// `take __sal_fn` when `once`): one `match` arm per variant, binding the payload to
    /// `__sal_c<j>` and calling its lifted function with the payload first (a family no value
    /// is ever built for gets [`empty_arm`]).
    // @sace-calls arm
    // @sace-calls call_args
    // @sace-calls empty_arm
    // @sace-calls lower_ty
    // @sace-calls match_stmt
    // @sace-calls named
    // @sace-calls ret
    // @sace-calls value
    // @sace-calls var
    // @sace-calls variant
    fn apply_decl(&mut self, family: &str, apply: &str, f: &Family, once: bool) -> MonoResult<FnDecl> {
        let TypeExpr::Fn { params, ret: result, .. } = &f.sig else {
            return Err(MonoError::ty(apply, format!("`{}` is not a function type", f.sig)));
        };
        let span = Span::default();
        let fn_mode = if once { ParamMode::Take } else { ParamMode::Read };
        let mut sig_params = vec![Param { mode: fn_mode, name: "__sal_fn".to_string(), ty: named(family), default: None, span }];
        let mut forward = Vec::with_capacity(params.len());
        for (i, p) in params.iter().enumerate() {
            let name = format!("__sal_p{i}");
            sig_params.push(Param { mode: p.mode, name: name.clone(), ty: self.lower_ty(&p.ty)?, default: None, span });
            forward.push(CallArg { mode: p.mode, name: None, expr: var(&name), span });
        }
        let ret_ty = self.lower_ty(result)?;
        let is_unit = matches!(&ret_ty, TypeExpr::Named(n) if n == "Unit");
        let mut effects = EffectSet::none();
        let mut arms = Vec::with_capacity(f.variants.len());
        for v in &f.variants {
            effects.effects.extend(v.effects.effects.iter().cloned());
            let binds: Vec<String> = (0..v.captures.len()).map(|j| format!("__sal_c{j}")).collect();
            let mut args: Vec<CallArg> =
                v.captures.iter().zip(&binds).map(|(c, b)| CallArg { mode: c.mode, name: None, expr: var(b), span }).collect();
            args.extend(forward.iter().cloned());
            let call = call_args(&v.target, args, span);
            arms.push(arm(variant(&v.name, binds), vec![if is_unit { value(call) } else { ret(call) }]));
        }
        if arms.is_empty() {
            arms.push(empty_arm(family, apply, fn_mode, &forward, is_unit));
        }
        let sig = FnSig {
            name: apply.to_string(),
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: Vec::new(),
            params: sig_params,
            ret: ret_ty,
            effects,
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        };
        Ok(FnDecl { sig, export_name: None, contracts: Vec::new(), body: vec![match_stmt(var("__sal_fn"), arms)], target_overrides: Vec::new() })
    }
}

impl FnCx<'_> {
    /// The first-class value of `lifted` (captures held in the locals `args`): a variant of the
    /// family of the contextual `Fn` type, else of the closure's own type.
    // @sace-calls canon
    // @sace-calls expr
    // @sace-calls fn_family
    // @sace-calls fn_variant
    pub(crate) fn value_of(&mut self, lifted: &Lifted, args: &[String], exp: Option<&TypeExpr>, span: Span) -> MonoResult<Typed> {
        if let Some(c) = lifted.captures.iter().find(|c| c.mode == ParamMode::Edit) {
            return Err(self.err(format!("a closure capturing `{}` by `edit` cannot be used as a first-class `Fn` value", c.name)));
        }
        let sig = match exp {
            Some(t @ TypeExpr::Fn { .. }) => canon(t),
            _ => lifted.sig.clone(),
        };
        let family = self.m.fn_family(&sig)?;
        let variant = self.m.fn_variant(&family, lifted)?;
        if lifted.captures.is_empty() {
            return Ok((Expr::Var(variant, span), sig));
        }
        let mut out = Vec::with_capacity(args.len());
        for (cap, arg) in lifted.captures.iter().zip(args) {
            let x = Expr::Var(arg.clone(), span);
            out.push(CallArg { mode: cap.mode, name: Some(cap.name.clone()), expr: x, span });
        }
        Ok((call_args(&variant, out, span), sig))
    }
}
