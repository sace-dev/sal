//! Call classification: which backends lower each runtime, polymorphic and intrinsic builtin,
//! read off the [`crate::targets`] capability matrix, and closure attribution.
//!
//! Closures follow `sal-mir`: a closure literal passed straight to a call, or a `Fn` parameter,
//! is statically specialized into a `__sal_closure_N` helper and lowers on every target that
//! lowers its contents. A first-class function value (returned, stored in a field, element or
//! type argument, or bound to a local) is defunctionalized into a payload `choice` (plus
//! `Own<Env>` when it owns heap captures), which the WGSL and ST subsets reject.

use super::scan::Node;
use super::{CapabilityTier, TargetId, TargetIncompatibilityReason as Why, TargetProfile};
use crate::ast::{CallArg, EffectSet, Expr, FnParamType, Param, ParamMode, Stmt, TypeExpr};
use crate::builtins::lookup_builtin;
use crate::builtins::poly::{CORE_INTRINSICS, PolyTargetCap, poly_spec};
use crate::builtins::types::{self, VIEW_SCALAR};
use crate::checker::SymbolTable;
use crate::checker::generic_calls::poly_builtin_sig;
use crate::targets::{SecretSupport, lowers_builtin};

/// The capability a target needs to lower a Phase 1.1.2 polymorphic builtin once the module is
/// monomorphized, read from [`crate::builtins::poly::POLY_SPECS`].
fn poly_builtin_support(callee: &str) -> fn(&TargetProfile) -> bool {
    match poly_spec(callee).map_or(PolyTargetCap::Heap, |spec| spec.target_cap) {
        PolyTargetCap::Secret => |p| p.secret != SecretSupport::None,
        PolyTargetCap::PayloadChoice => |p| p.payload_choice,
        PolyTargetCap::Hash => |p| p.hash,
        PolyTargetCap::Slice => |p| p.slice,
        PolyTargetCap::Heap => |p| p.heap,
        PolyTargetCap::Own => |p| p.own,
    }
}

/// Whether C11 and WASM can view elements of type `ty` through a `Slice<T>` (non-`Decimal`
/// scalars; nominal units fail closed because their base is not resolved here).
pub(super) fn is_view_scalar(ty: &TypeExpr) -> bool {
    matches!(ty, TypeExpr::Named(n) if types::has_flag(n, VIEW_SCALAR))
}

impl Node {
    // @sace-calls reject
    // @sace-calls use_variant
    // @sace-calls use_builtin
    // @sace-calls use_effect
    // @sace-calls use_named_type
    // @sace-calls poly_builtin_sig
    // @sace-calls poly_builtin_support
    // @sace-calls reject_unless
    pub(super) fn use_call(&mut self, callee: &str, table: &SymbolTable) {
        if table.records.contains_key(callee) {
            self.types.insert(callee.to_string());
        } else if table.variants_to_choice.contains_key(callee) {
            self.use_variant(callee, table);
        } else if table.functions.contains_key(callee) {
            self.calls.insert(callee.to_string());
        } else if matches!(callee, "Some" | "None" | "Ok" | "Err") {
            let name = if matches!(callee, "Some" | "None") { "Option" } else { "Result" };
            self.reject_unless(|p| p.payload_choice, &Why::UsesGenericType(name.to_string()));
        } else if let Some(sig) = poly_builtin_sig(callee) {
            for effect in &sig.effects.effects {
                self.use_effect(effect);
            }
            // Structural `hash` folds 64-bit words.
            if callee == "hash" {
                self.use_named_type("UInt64");
            }
            self.reject_unless(poly_builtin_support(callee), &Why::UsesBuiltin(callee.to_string()));
        } else if CORE_INTRINSICS.contains(&callee) {
            // Lowered by every backend; operand types are checked via their declarations.
        } else if let Some(spec) = crate::builtins::float_math::float_math(callee) {
            // Pure scalar intrinsics: `f64*` needs 64-bit scalars, `gpuSample*` a GPU texture.
            self.use_named_type(spec.ty());
            if spec.op.is_gpu_sample() {
                self.reject_unless(|p| p.gpu_texture, &Why::UsesBuiltin(callee.to_string()));
            }
        } else if callee.starts_with("$spec.") {
            // Parser-desugared proof annotation (`invariant`, `decreases`, `forall`, `exists`):
            // never a symbol edge. Its operands are still scanned by the caller, since `sal-mir`
            // lowers loop clauses to run-time checks and quantifiers to loops.
        } else if lookup_builtin(callee).is_some() {
            self.use_builtin(callee);
        } else {
            self.calls.insert(callee.to_string());
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    // @sace-calls use_named_type
    // @sace-calls use_effect
    // @sace-calls lowers_builtin
    /// A runtime builtin call: its effects and types, and a rejection on every target whose
    /// capability row (`crate::targets::lowers_builtin`) does not lower it.
    pub(super) fn use_builtin(&mut self, name: &str) {
        if let Some(spec) = lookup_builtin(name) {
            for effect in spec.effects {
                self.use_effect(effect);
            }
            if spec.ret == "Decimal" || spec.params.iter().any(|(_, ty)| *ty == "Decimal") {
                self.use_named_type("Decimal");
            } else if ["string", "bytes", "list", "map", "pool", "set", "queue"]
                .iter()
                .any(|prefix| name.starts_with(prefix))
            {
                self.raise(CapabilityTier::Alloc);
            }
        }
        let reason = Why::UsesBuiltin(name.to_string());
        for target in TargetId::ALL {
            if !lowers_builtin(target, name) {
                self.reject(&[target], &reason);
            }
        }
    }
}

impl Node {
    // @sace-calls use_closure
    // @sace-calls use_expr
    /// A call operand. A closure literal passed straight to a call is specialized statically,
    /// so only its contents count; anything else is an ordinary expression.
    pub(super) fn use_operand(&mut self, expr: &Expr, table: &SymbolTable) {
        match expr {
            Expr::Closure { params, ret_type, effects, body, .. } => {
                self.use_closure(params, ret_type, effects, body, table);
            }
            _ => self.use_expr(expr, table),
        }
    }

    // @sace-calls use_param
    // @sace-calls use_type
    // @sace-calls use_effect
    // @sace-calls use_stmts
    // @sace-calls in_scope
    /// Attribute a closure's parameter, return and effect types and its body to the enclosing
    /// symbol; escape is decided by the caller. Its parameters end with its body.
    pub(super) fn use_closure(
        &mut self,
        params: &[Param],
        ret: &TypeExpr,
        effects: &EffectSet,
        body: &[Stmt],
        table: &SymbolTable,
    ) {
        self.in_scope(&[], |node| {
            for param in params {
                node.use_param(param, table);
            }
            node.use_type(ret);
            effects.effects.iter().for_each(|effect| node.use_effect(effect));
            node.use_stmts(body, table);
        });
    }

    // @sace-calls use_param_type
    // @sace-calls use_edit_param
    /// A function or closure parameter (an `edit` one passed by reference as its target's
    /// capability row allows); a `Fn`-typed one becomes a closure-valued local.
    pub(super) fn use_param(&mut self, param: &Param, table: &SymbolTable) {
        self.use_param_type(&param.ty);
        if param.mode == ParamMode::Edit {
            self.use_edit_param(&param.ty, table);
        }
        if matches!(param.ty, TypeExpr::Fn { .. }) {
            self.fn_locals.insert(param.name.clone(), Some(param.ty.clone()));
        } else {
            self.fn_locals.remove(&param.name);
        }
    }

    // @sace-calls use_fn_parts
    // @sace-calls use_type
    /// A type in a parameter slot: a `Fn` there is a higher-order argument, specialized per call
    /// site, so it does not escape.
    fn use_param_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Fn { params, ret, effects, .. } => self.use_fn_parts(params, ret, effects),
            _ => self.use_type(ty),
        }
    }

    // @sace-calls use_param_type
    // @sace-calls use_type
    // @sace-calls use_effect
    /// The parameter, return and effect parts of a function type. A returned `Fn` escapes.
    pub(super) fn use_fn_parts(&mut self, params: &[FnParamType], ret: &TypeExpr, effects: &EffectSet) {
        params.iter().for_each(|param| self.use_param_type(&param.ty));
        self.use_type(ret);
        effects.effects.iter().for_each(|effect| self.use_effect(effect));
    }

    // @sace-calls fn_value
    // @sace-calls reject_unless
    /// Track whether a `let` binds a function value, so a later call through it is indirect. A
    /// function value bound to a local is first-class data: a payload `choice` on WGSL and ST.
    pub(super) fn bind_local(&mut self, name: &str, ty: Option<&TypeExpr>, value: &Expr, table: &SymbolTable) {
        let bound = match ty {
            Some(ty @ TypeExpr::Fn { .. }) => FnValue::Yes(Some(ty.clone())),
            Some(_) => FnValue::No,
            None => self.fn_value(value, table),
        };
        if let FnValue::Yes(ty) = bound {
            self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
            self.fn_locals.insert(name.to_string(), ty);
        } else {
            self.fn_locals.remove(name);
        }
    }

    /// Scans a nested scope in which `shadowed` names are plain values; the closure-valued
    /// locals bound inside end with it.
    pub(super) fn in_scope(&mut self, shadowed: &[String], scan: impl FnOnce(&mut Self)) {
        let outer = self.fn_locals.clone();
        for name in shadowed {
            self.fn_locals.remove(name);
        }
        scan(self);
        self.fn_locals = outer;
    }

    /// A closure literal, or a closure-valued local, which `sal-mir` specializes where it is
    /// called or passed to a `Fn` parameter.
    pub(super) fn is_static_fn(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Closure { .. } => true,
            Expr::Var(name, _) => self.fn_locals.contains_key(name),
            _ => false,
        }
    }

    // @sace-calls is_static_fn
    // @sace-calls use_operand
    // @sace-calls use_value
    /// Arguments of a direct call. A closure literal or closure-valued local passed to a `Fn`
    /// parameter of a declared function (not shadowed by a local) is specialized statically;
    /// any function value passed elsewhere (a record or choice constructor, a builtin, a call
    /// through a function value) is stored as data.
    pub(super) fn use_call_args(&mut self, callee: &str, args: &[CallArg], table: &SymbolTable) {
        let sig = table.functions.get(callee).filter(|_| !self.fn_locals.contains_key(callee));
        for (index, arg) in args.iter().enumerate() {
            let param = sig.and_then(|sig| match &arg.name {
                Some(name) => sig.params.iter().find(|p| p.name == *name),
                None => sig.params.get(index),
            });
            if param.is_some_and(|p| matches!(p.ty, TypeExpr::Fn { .. })) && self.is_static_fn(&arg.expr) {
                self.use_operand(&arg.expr, table);
            } else {
                self.use_value(&arg.expr, table);
            }
        }
    }

    // @sace-calls fn_value
    // @sace-calls reject_unless
    // @sace-calls use_expr
    /// An expression whose value may be stored: a function value there is a payload `choice`.
    pub(super) fn use_value(&mut self, expr: &Expr, table: &SymbolTable) {
        if matches!(self.fn_value(expr, table), FnValue::Yes(_)) {
            self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
        }
        self.use_expr(expr, table);
    }

    // @sace-calls call_result
    /// Whether `expr` may evaluate to a function value, as far as a type-free scan can tell;
    /// shapes it cannot resolve count as function values (fail closed).
    pub(super) fn fn_value(&self, expr: &Expr, table: &SymbolTable) -> FnValue {
        let any = |values: Vec<FnValue>| {
            values.into_iter().find(|v| matches!(v, FnValue::Yes(_))).unwrap_or(FnValue::No)
        };
        let tail = |body: &[Stmt]| match body.last() {
            Some(Stmt::Expr { expr, .. }) => self.fn_value(expr, table),
            _ => FnValue::No,
        };
        match expr {
            Expr::Closure { params, ret_type, effects, .. } => FnValue::Yes(Some(TypeExpr::Fn {
                params: params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: p.ty.clone() }).collect(),
                ret: ret_type.clone(),
                effects: effects.clone(),
                once: false, contracts: Box::default() })),
            Expr::Var(name, _) => self.fn_locals.get(name).map_or(FnValue::No, |ty| FnValue::Yes(ty.clone())),
            Expr::Cast { ty: ty @ TypeExpr::Fn { .. }, .. } => FnValue::Yes(Some(ty.clone())),
            // A local shadowing a declared function: either may be the callee (fail closed).
            Expr::Call { callee, .. } => {
                let local = self.fn_locals.get(callee).map_or(FnValue::No, |ty| call_result(ty.as_ref()));
                let declared = match table.functions.get(callee) {
                    Some(sig) if matches!(sig.ret, TypeExpr::Fn { .. }) => FnValue::Yes(Some(sig.ret.clone())),
                    _ => FnValue::No,
                };
                any(vec![local, declared])
            }
            Expr::CallExpr { callee, .. } => match self.fn_value(callee, table) {
                FnValue::Yes(ty) => call_result(ty.as_ref()),
                FnValue::No => FnValue::Yes(None),
            },
            // Without the base's type, any record field of that name with a `Fn` type counts.
            Expr::FieldAccess { field, .. } => any(
                table
                    .records
                    .values()
                    .flat_map(|record| &record.fields)
                    .filter(|f| f.name == *field && matches!(f.ty, TypeExpr::Fn { .. }))
                    .map(|f| FnValue::Yes(Some(f.ty.clone())))
                    .collect(),
            ),
            Expr::If { then_body, else_body, .. } | Expr::IfLet { then_body, else_body, .. } => any(vec![tail(then_body), tail(else_body)]),
            Expr::Match { arms, .. } => any(arms.iter().map(|arm| tail(&arm.body)).collect()),
            _ => FnValue::No,
        }
    }
}

/// Whether an expression may evaluate to a function value.
#[derive(Debug, Clone)]
pub(super) enum FnValue {
    No,
    /// A function value, with its `Fn` type when known.
    Yes(Option<TypeExpr>),
}

/// The value of calling a function of type `ty`; an unknown type fails closed.
fn call_result(ty: Option<&TypeExpr>) -> FnValue {
    match ty {
        Some(TypeExpr::Fn { ret, .. }) if matches!(**ret, TypeExpr::Fn { .. }) => FnValue::Yes(Some((**ret).clone())),
        Some(TypeExpr::Fn { .. }) => FnValue::No,
        _ => FnValue::Yes(None),
    }
}
