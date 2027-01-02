//! Direct (non-transitive) facts for one symbol, plus its outgoing dependency edges.

use super::{CapabilityTier, SymbolTargetReport, TargetCompat, TargetId, TargetIncompatibilityReason as Why};
use crate::ast::{AstChild, ChoiceDecl, Expr, FnSig, MatchArm, ParamMode, Pattern, Stmt, TypeExpr};
use crate::checker::SymbolTable;
use crate::checker::closures::syntactic_captures;
use crate::checker::generics::builtin_generic_arity;
use crate::contract::ResourceFacts;
use std::collections::{BTreeMap, BTreeSet};

/// `(namespace, name)`.
pub(super) type Key = (&'static str, String);

#[derive(Debug, Clone, Default)]
pub(super) struct Node {
    pub(super) facts: ResourceFacts,
    reasons: BTreeMap<TargetId, BTreeSet<Why>>,
    pub(super) types: BTreeSet<String>,
    pub(super) calls: BTreeSet<String>,
    /// Closure-valued locals in scope (`Fn` parameters, closure lets), with their `Fn` type when
    /// known: calling one is an indirect call specialized at its definition, never a symbol edge.
    pub(super) fn_locals: BTreeMap<String, Option<TypeExpr>>,
    /// Evident types of the locals in scope (parameters, typed or constructor `let`s).
    pub(super) local_types: BTreeMap<String, TypeExpr>,
    /// Every `T` of a `Secret<T>` written or created here, for [`Node::check_stack_secrets`].
    pub(super) secret_args: Vec<TypeExpr>,
    /// Current item namespace (for same-namespace UFCS resolution).
    pub(super) namespace: Vec<String>,
}

impl Node {
    // @sace-calls reject
    // @sace-calls raise
    pub(super) fn reject(&mut self, targets: &[TargetId], reason: &Why) {
        for &target in targets {
            self.reasons.entry(target).or_default().insert(reason.clone());
        }
    }

    pub(super) fn raise(&mut self, tier: CapabilityTier) {
        self.facts.capability_tier = self.facts.capability_tier.max(tier);
    }// @sace-calls use_named_type
    // @sace-calls use_value_generic
    // @sace-calls builtin_generic_arity
    // @sace-calls use_fn_parts
    // @sace-calls reject_unless
        // @sace-calls use_named_type
    // @sace-calls use_value_generic
    // @sace-calls builtin_generic_arity
    // @sace-calls use_fn_parts
    // @sace-calls reject_unless
    pub(super) fn use_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named(name) => self.use_named_type(name),
            // A function value held as data (a return value, field, element or type argument)
            // lowers to a defunctionalized payload `choice`, which the device subsets reject.
            TypeExpr::Fn { params, ret, effects, .. } => {
                self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
                self.use_fn_parts(params, ret, effects);
            }
            TypeExpr::Array { elem, size } => {
                // WGSL has no zero-length `array<T, 0>`.
                if *size == 0 {
                    self.reject_unless(|p| p.zero_array, &Why::UsesFixedArray);
                }
                self.use_type(elem);
            }
            TypeExpr::IntLit(_) => {}
            TypeExpr::Binary { lhs, rhs, .. } => {
                self.use_type(lhs);
                self.use_type(rhs);
            }
            TypeExpr::Group(inner) => self.use_type(inner),
            TypeExpr::Generic { name, args } if builtin_generic_arity(name).is_none() => {
                // A user generic record/choice: its facts arrive through the type edge.
                self.types.insert(name.clone());
                args.iter().for_each(|arg| self.use_type(arg));
            }
            TypeExpr::Generic { name, args } => {
                // Typed containers and `Own` boxes need the heap runtime only Native links.
                if crate::builtins::types::has_flag(name, crate::builtins::types::HEAP) {
                    self.raise(CapabilityTier::Alloc);
                    let why = Why::UsesHeapType(name.clone());
                    if name == "Own" {
                        self.reject_unless(|p| p.own, &why);
                    } else if matches!(name.as_str(), "Pool" | "Set" | "Queue") {
                        self.reject_unless(|p| p.pool_queue_set, &why);
                    } else {
                        self.reject_unless(|p| p.heap, &why);
                    }
                } else {
                    self.use_value_generic(name, args);
                }
                for arg in args {
                    self.use_type(arg);
                }
            }
        }
    }

    // @sace-calls raise
    // @sace-calls reject_unless
        // @sace-calls raise
    // @sace-calls reject_unless
    pub(super) fn use_effect(&mut self, effect: &str) {
        let spec = crate::builtins::effects::effect_spec(effect);
        if spec.is_some_and(|e| e.needs_alloc_tier) {
            self.raise(CapabilityTier::Alloc);
        }
        let reason = Why::UsesEffect(effect.to_string());
        if effect == "concurrent" {
            self.reject_unless(|p| p.fibers, &reason);
        } else if spec.is_some_and(|e| e.is_hosted) {
            self.reject_unless(|p| p.hosted_effects, &reason);
        } else {
            self.reject_unless(|p| p.effects, &reason);
        }
        self.facts.may_alloc |= effect == "alloc";
        self.facts.may_suspend |= spec.is_some_and(|e| e.may_suspend);
        self.facts.uses_ffi |= effect == "ffi";
    }// @sace-calls use_type
    // @sace-calls use_effect
    // @sace-calls use_param
    // @sace-calls reject_unless
    pub(super) fn use_sig(&mut self, sig: &FnSig, table: &SymbolTable) {
        for effect in &sig.effects.effects {
            self.use_effect(effect);
        }
        for param in &sig.params {
            if let Some(default) = &param.default {
                self.use_expr(default, table);
            }
            self.local_types.insert(param.name.clone(), param.ty.clone());
            self.use_param(param, table);
        }
        self.use_type(&sig.ret);
        if matches!(sig.ret, TypeExpr::Array { .. }) {
            self.reject_unless(|p| p.array_return, &Why::UsesFixedArray);
        }
    }

    // @sace-calls use_type
    // @sace-calls reject_unless
    pub(super) fn use_choice(&mut self, choice: &ChoiceDecl) {
        self.reject_unless(|p| p.match_, &Why::UsesChoiceOrMatch);
        if choice.variants.iter().any(|v| !v.fields.is_empty()) {
            self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
        }
        for field in choice.variants.iter().flat_map(|v| &v.fields) {
            self.use_type(&field.ty);
        }
    }

    pub(super) fn use_variant(&mut self, name: &str, table: &SymbolTable) {
        if let Some(choice) = table.variants_to_choice.get(name) {
            self.types.insert(choice.clone());
        }
    }// @sace-calls use_type
    // @sace-calls use_variant
    // @sace-calls use_expr
    // @sace-calls use_match
    // @sace-calls bind_local, bind_type
    // @sace-calls in_scope
        // @sace-calls use_type
    // @sace-calls use_expr
    // @sace-calls bind_local
    // @sace-calls bind_type
    // @sace-calls use_match
    // @sace-calls in_scope
    pub(super) fn use_stmts(&mut self, stmts: &[Stmt], table: &SymbolTable) {
        // A block's closure-valued locals and local types end with it.
        let outer = (self.fn_locals.clone(), self.local_types.clone());
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    if let Some(ty) = ty {
                        self.use_type(ty);
                    }
                    // The initializer is scanned before the name it binds is in scope.
                    self.use_expr(value, table);
                    self.bind_local(name, ty.as_ref(), value, table);
                    self.bind_type(name, ty.as_ref(), value, table);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.use_expr(start, table);
                    self.use_expr(end, table);
                    self.in_scope(std::slice::from_ref(var), |node| node.use_stmts(body, table));
                }
                Stmt::ForEach { var, iter, body, .. } => {
                    self.use_expr(iter, table);
                    let elem = self.evident_type(iter, table).and_then(|ty| match ty {
                        TypeExpr::Array { elem, .. } => Some(*elem),
                        TypeExpr::Generic { name, mut args }
                            if (name == "List" || name == "Slice") && args.len() == 1 =>
                        {
                            args.pop()
                        }
                        _ => None,
                    });
                    self.in_scope(std::slice::from_ref(var), |node| {
                        if let Some(elem_ty) = elem {
                            node.local_types.insert(var.clone(), elem_ty);
                        }
                        node.use_stmts(body, table);
                    });
                }
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                    let arms = [
                        MatchArm { pattern: pattern.clone(), guard: None, body: then_body.clone(), span: *span },
                        MatchArm { pattern: Pattern::Wildcard, guard: None, body: else_body.clone(), span: *span },
                    ];
                    self.use_match(scrutinee, &arms, table);
                }
                Stmt::Match { scrutinee, arms, .. } => self.use_match(scrutinee, arms, table),
                Stmt::Fiber(fiber) => {
                    self.reject_unless(|p| p.fibers, &Why::UsesEffect("concurrent".to_string()));
                    for arm in &fiber.arms {
                        arm.args.iter().for_each(|arg| self.use_expr(&arg.expr, table));
                        self.in_scope(arm.binding.as_slice(), |node| node.use_stmts(&arm.body, table));
                    }
                }
                _ => stmt.visit_children(|child| match child {
                    AstChild::Expr(e) => self.use_expr(e, table),
                    AstChild::Block(b) => self.use_stmts(b, table),
                }),
            }
        }
        (self.fn_locals, self.local_types) = outer;
    }// @sace-calls reject
    // @sace-calls use_type
    // @sace-calls use_named_type
    // @sace-calls use_variant
    // @sace-calls use_call
    // @sace-calls use_operand
    // @sace-calls use_closure
    // @sace-calls use_match
    // @sace-calls use_call_args
    // @sace-calls use_value
    // @sace-calls is_static_fn
    // @sace-calls use_edit_captures
    // @sace-calls reject_unless
    // @sace-calls use_secret_call
        // @sace-calls use_named_type
    // @sace-calls use_variant
    // @sace-calls use_type
    // @sace-calls use_call
    // @sace-calls use_secret_call
    // @sace-calls resolve_method_callee
    // @sace-calls use_edit_captures
    // @sace-calls use_call_args
    // @sace-calls use_stmts
    // @sace-calls use_value
    // @sace-calls use_match
    // @sace-calls use_closure
    // @sace-calls is_static_fn
    // @sace-calls use_operand
    // @sace-calls reject
    // @sace-calls reject_unless
    pub(super) fn use_expr(&mut self, expr: &Expr, table: &SymbolTable) {
        match expr {
            Expr::IntLit(n, _) if !(i128::from(i32::MIN)..=i128::from(u32::MAX)).contains(n) => {
                return self.use_named_type("Int");
            }
            Expr::FloatLit(v, _, _) if !v.is_finite() || v.abs() > f64::from(f32::MAX) => {
                return self.use_named_type("Float");
            }
            Expr::StrLit(..) => return self.use_named_type("String"),
            Expr::Var(name, _) => return self.use_variant(name, table),
            Expr::UnitWrap { unit, .. } => {
                self.types.insert(unit.clone());
            }
            Expr::Cast { ty, .. } => self.use_type(ty),
            Expr::Unary { expr: inner, .. } if matches!(inner.as_ref(), Expr::IntLit(..)) => {
                return match expr.integer_literal() {
                    Some(n) if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&n) => {}
                    Some(_) => self.use_named_type("Int"),
                    None => self.use_expr(inner, table),
                };
            }
            Expr::Try { .. } => {
                // A `match` over a payload choice once monomorphized.
                self.reject_unless(|p| p.payload_choice, &Why::UsesGenericType("Result".to_string()));
            }
            Expr::Call { callee, args, type_args, .. } => {
                type_args.iter().for_each(|ty| self.use_type(ty));
                // A closure-valued local shadowing a declared function keeps the edge (fail closed).
                if !self.fn_locals.contains_key(callee) || table.functions.contains_key(callee) {
                    self.use_call(callee, table);
                }
                if callee == "secret" && !table.functions.contains_key(callee) {
                    self.use_secret_call(args.first().map(|arg| &arg.expr), table);
                }
                args.iter().for_each(|arg| self.use_edit_captures(&arg.expr, table));
                return self.use_call_args(callee, args, table);
            }
            Expr::MethodCall { receiver, method, args, .. } => {
                let recv_ty = self.evident_type(receiver, table);
                let field_fn = |ty: &TypeExpr| table.record_instance(ty).is_some_and(|(_, fields)| fields.iter().any(|f| f.name == *method && matches!(f.ty, TypeExpr::Fn { .. })));
                if recv_ty.as_ref().is_some_and(field_fn) {
                    self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
                } else if let Some(callee) = recv_ty.as_ref().and_then(|ty| crate::checker::methods::resolve_method_callee(table, ty, method, &self.namespace)) {
                    self.use_call(&callee, table);
                    self.use_edit_captures(receiver, table);
                    args.iter().for_each(|arg| self.use_edit_captures(&arg.expr, table));
                }
            }
            Expr::ArrayLit { elements, .. } => {
                return elements.iter().for_each(|e| self.use_value(e, table));
            }
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                let arms = [
                    MatchArm { pattern: (**pattern).clone(), guard: None, body: then_body.clone(), span: *span },
                    MatchArm { pattern: Pattern::Wildcard, guard: None, body: else_body.clone(), span: *span },
                ];
                return self.use_match(scrutinee, &arms, table);
            }
            Expr::Match { scrutinee, arms, .. } => return self.use_match(scrutinee, arms, table),
            // Anywhere but a direct call operand a closure is a first-class value.
            Expr::Closure { params, ret_type, effects, body, .. } => {
                self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
                self.use_edit_captures(expr, table);
                return self.use_closure(params, ret_type, effects, body, table);
            }
            // Only a closure literal or a closure-valued local called in place is specialized
            // (`sal-mir` lowers `(f)(x)` as `f(x)`); any other callee is a run-time function value.
            Expr::CallExpr { callee, args, .. } => {
                if !self.is_static_fn(callee) {
                    self.reject_unless(|p| p.payload_choice, &Why::UsesPayloadChoice);
                }
                self.use_edit_captures(callee, table);
                self.use_operand(callee, table);
                return args.iter().for_each(|arg| self.use_value(&arg.expr, table));
            }
            _ => {}
        }
        expr.visit_children(|child| match child {
            AstChild::Expr(e) => self.use_expr(e, table),
            AstChild::Block(b) => self.use_stmts(b, table),
        });
    }

    /// The evident type of `value`: a record or choice constructor, a declared function's
    /// result, a cast, or the typed local it copies.
    pub(super) fn evident_type(&self, value: &Expr, table: &SymbolTable) -> Option<TypeExpr> {
        match value {
            Expr::Var(other, _) => self.local_types.get(other).cloned(),
            Expr::Call { callee, .. } if table.records.contains_key(callee) => Some(TypeExpr::named(callee)),
            Expr::Call { callee, .. } => table.variants_to_choice.get(callee).map(TypeExpr::named).or_else(|| table.functions.get(callee).map(|f| f.ret.clone())),
            Expr::Cast { ty, .. } => Some(ty.clone()),
            _ => None,
        }
    }

    // @sace-calls evident_type
    /// Records the evident type of a `let`: its annotation, else [`Node::evident_type`].
    fn bind_type(&mut self, name: &str, ty: Option<&TypeExpr>, value: &Expr, table: &SymbolTable) {
        match ty.cloned().or_else(|| self.evident_type(value, table)) {
            Some(ty) => self.local_types.insert(name.to_string(), ty),
            None => self.local_types.remove(name),
        };
    }

    // @sace-calls syntactic_captures, use_edit_param
    /// Mode A lowers a closure literal's `edit` captures to leading `edit` parameters of its lifted
    /// `__sal_closure_K` / `__sal_ho_N` helper, so each needs what an `edit` parameter of its type
    /// needs (Kotlin and JS reject scalars, per `crate::targets::EditSupport`); a capture of no
    /// evident type counts as scalar.
    fn use_edit_captures(&mut self, expr: &Expr, table: &SymbolTable) {
        let Expr::Closure { params, body, .. } = expr else { return };
        for (name, mode) in syntactic_captures(params, body) {
            if mode == ParamMode::Edit {
                let ty = self.local_types.get(&name).cloned().unwrap_or_else(TypeExpr::unit);
                self.use_edit_param(&ty, table);
            }
        }
    }

    // @sace-calls reject_unless
    // @sace-calls use_expr
    // @sace-calls use_variant
    // @sace-calls use_stmts
    // @sace-calls in_scope
    /// Statement and expression `match`: WGSL lowers neither.
    fn use_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], table: &SymbolTable) {
        self.reject_unless(|p| p.match_, &Why::UsesChoiceOrMatch);
        self.use_expr(scrutinee, table);
        for arm in arms {
            let mut variants = Vec::new();
            arm.pattern.visit_variants(&mut |name| variants.push(name.to_string()));
            for name in &variants { self.use_variant(name, table); }
            let bindings = arm.pattern.bound_names();
            self.in_scope(&bindings, |node| {
                if let Some(guard) = &arm.guard { node.use_expr(guard, table); }
                node.use_stmts(&arm.body, table);
            });
        }
    }

    // @sace-calls reject
    // @sace-calls raise
    /// Merge one dependency into this node and report whether anything changed.
    ///
    /// Type dependencies contribute their reasons verbatim; calls contribute `TransitiveCallee`.
    pub(super) fn absorb(&mut self, (namespace, name): &Key, dep: &Self) -> bool {
        let state = |n: &Self| {
            let count: usize = n.reasons.values().map(BTreeSet::len).sum();
            let f = &n.facts;
            (f.capability_tier, f.may_alloc, f.may_suspend, f.uses_decimal, f.uses_ffi, count)
        };
        let before = state(self);
        self.raise(dep.facts.capability_tier);
        self.facts.may_alloc |= dep.facts.may_alloc;
        self.facts.may_suspend |= dep.facts.may_suspend;
        self.facts.uses_decimal |= dep.facts.uses_decimal;
        self.facts.uses_ffi |= dep.facts.uses_ffi;
        for (&target, reasons) in &dep.reasons {
            if *namespace == "type" {
                self.reasons.entry(target).or_default().extend(reasons.iter().cloned());
            } else if !reasons.is_empty() {
                self.reject(&[target], &Why::TransitiveCallee(name.clone()));
            }
        }
        before != state(self)
    }

        pub(super) fn finish(mut self) -> SymbolTargetReport {
        let targets: BTreeMap<TargetId, TargetCompat> = TargetId::ALL
            .into_iter()
            .map(|target| {
                let compat = match self.reasons.remove(&target) {
                    Some(reasons) if !reasons.is_empty() => {
                        TargetCompat::Incompatible(reasons.into_iter().collect())
                    }
                    _ => TargetCompat::Compatible,
                };
                (target, compat)
            })
            .collect();
        self.facts.compatible_targets = targets
            .iter()
            .filter(|(_, compat)| **compat == TargetCompat::Compatible)
            .map(|(target, _)| *target)
            .collect();
        SymbolTargetReport { facts: self.facts, targets, target_facts: BTreeMap::new() }
    }
}
