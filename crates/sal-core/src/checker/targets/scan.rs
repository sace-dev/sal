//! Direct (non-transitive) facts for one symbol, plus its outgoing dependency edges.

use super::lowering::is_view_scalar;
use super::{
    CapabilityTier, DEVICE, EMITTED, SymbolTargetReport, TargetCompat, TargetId,
    TargetIncompatibilityReason as Why,
};
use crate::ast::{ChoiceDecl, Expr, FnSig, MatchArm, ParamMode, Pattern, Stmt, TypeExpr};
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
    // @sace-calls reject
    pub(super) fn use_type(&mut self, ty: &TypeExpr) {
        match ty {
            TypeExpr::Named(name) => self.use_named_type(name),
            // A function value held as data (a return value, field, element or type argument)
            // lowers to a defunctionalized payload `choice`, which the device subsets reject.
            TypeExpr::Fn { params, ret, effects, .. } => {
                self.reject(DEVICE, &Why::UsesPayloadChoice);
                self.use_fn_parts(params, ret, effects);
            }
            TypeExpr::Array { elem, size } => {
                // WGSL has no zero-length `array<T, 0>`.
                if *size == 0 {
                    self.reject(&[TargetId::Wgsl], &Why::UsesFixedArray);
                }
                self.use_type(elem);
            }
            TypeExpr::Generic { name, args } if builtin_generic_arity(name).is_none() => {
                // A user generic record/choice: its facts arrive through the type edge.
                self.types.insert(name.clone());
                args.iter().for_each(|arg| self.use_type(arg));
            }
            TypeExpr::Generic { name, args } => {
                // Typed containers and `Own` boxes need the heap runtime only Native links.
                if matches!(name.as_str(), "List" | "Map" | "Set" | "Queue" | "Pool" | "Own") {
                    self.raise(CapabilityTier::Alloc);
                    let reason = Why::UsesHeapType(name.clone());
                    self.reject(EMITTED, &reason);
                    self.reject(&[TargetId::Wasm], &reason);
                } else {
                    self.use_value_generic(name, args);
                }
                for arg in args {
                    self.use_type(arg);
                }
            }
        }
    }// @sace-calls is_view_scalar
    // @sace-calls reject
    /// Heap-free built-in generics. Monomorphization lowers `Option` / `Result` to payload
    /// choices, which WGSL and ST reject; `Slice<T>` is a borrowed view that costs exactly what
    /// its element costs, lowered everywhere but WGSL / ST, and over scalar elements only on C11
    /// and WASM. No source emitter lowers `Secret<T>` or `Id<T>`; WASM peels `Secret<T>` to `T`.
    fn use_value_generic(&mut self, name: &str, args: &[TypeExpr]) {
        let reason = Why::UsesGenericType(name.to_string());
        match name {
            "Option" | "Result" => self.reject(DEVICE, &reason),
            "Slice" => {
                self.reject(DEVICE, &reason);
                if !args.iter().all(is_view_scalar) {
                    self.reject(&[TargetId::Wasm, TargetId::C11], &reason);
                }
            }
            _ => {
                self.reject(EMITTED, &reason);
                if name != "Secret" {
                    self.reject(&[TargetId::Wasm], &reason);
                }
            }
        }
    }// @sace-calls raise
    // @sace-calls reject
    pub(super) fn use_named_type(&mut self, name: &str) {
        use TargetId::{C11, Js, St, Wasm, Wgsl};
        match name {
            "Bool" | "Unit" | "Float32" | "Int32" | "UInt32" => {}
            "Int8" | "Int16" | "UInt8" | "UInt16" => self.reject(&[Wgsl], &Why::UsesNarrowScalar(name.to_string())),
            "Int" | "Int64" | "UInt64" | "Float" | "Float64" => {
                self.raise(CapabilityTier::Core64);
                self.reject(&[Wgsl], &Why::Uses64BitScalar(name.to_string()));
            }
            "Int128" | "UInt128" => {
                self.raise(CapabilityTier::Core64);
                self.reject(&[Wasm, Wgsl, St, Js, TargetId::Swift, TargetId::Kotlin], &Why::Uses128BitScalar(name.to_string()));
            }
            "Decimal" => {
                self.facts.uses_decimal = true;
                self.raise(CapabilityTier::Core64);
                self.reject(DEVICE, &Why::UsesDecimal);
            }
            "String" => {
                self.raise(CapabilityTier::Alloc);
                self.reject(&[Wasm, Wgsl, St], &Why::UsesHeapType(name.to_string()));
            }
            "StrSlice" => {
                self.reject(EMITTED, &Why::UsesGenericType(name.to_string()));
                self.reject(&[Wasm], &Why::UsesGenericType(name.to_string()));
            }
            "Bytes" => {
                self.raise(CapabilityTier::Alloc);
                self.reject(&[Wasm, C11, Js, Wgsl, St], &Why::UsesHeapType(name.to_string()));
            }
            param if crate::ast::is_type_param_name(param) => {}
            user => {
                self.types.insert(user.to_string());
            }
        }
    }// @sace-calls raise
    // @sace-calls reject
    pub(super) fn use_effect(&mut self, effect: &str) {
        let hosted = matches!(effect, "alloc" | "io" | "net" | "log");
        if hosted {
            self.raise(CapabilityTier::Alloc);
        }
        let targets = if hosted || effect == "ffi" { DEVICE } else { &[TargetId::Wgsl][..] };
        self.reject(targets, &Why::UsesEffect(effect.to_string()));
        self.facts.may_alloc |= effect == "alloc";
        self.facts.may_suspend |= matches!(effect, "io" | "net");
        self.facts.uses_ffi |= effect == "ffi";
    }// @sace-calls use_type
    // @sace-calls use_effect
    // @sace-calls use_param
    // @sace-calls reject
    pub(super) fn use_sig(&mut self, sig: &FnSig, table: &SymbolTable) {
        for effect in &sig.effects.effects {
            self.use_effect(effect);
        }
        for param in &sig.params {
            self.local_types.insert(param.name.clone(), param.ty.clone());
            self.use_param(param, table);
        }
        self.use_type(&sig.ret);
        if matches!(sig.ret, TypeExpr::Array { .. }) {
            self.reject(&[TargetId::C11], &Why::UsesFixedArray);
        }
    }

    // @sace-calls reject
    /// Kotlin passes only records by reference; JS also passes choices.
    pub(super) fn use_edit_param(&mut self, ty: &TypeExpr, table: &SymbolTable) {
        let name = match ty {
            TypeExpr::Named(name) => name.as_str(),
            TypeExpr::Generic { .. } | TypeExpr::Array { .. } | TypeExpr::Fn { .. } => "",
        };
        if table.records.contains_key(name) {
            return;
        }
        self.reject(&[TargetId::Kotlin], &Why::UsesScalarEdit);
        if !table.choices.contains_key(name) {
            self.reject(&[TargetId::Js], &Why::UsesScalarEdit);
        }
    }// @sace-calls use_type
    // @sace-calls reject
    pub(super) fn use_choice(&mut self, choice: &ChoiceDecl) {
        self.reject(&[TargetId::Wgsl], &Why::UsesChoiceOrMatch);
        if choice.variants.iter().any(|v| !v.fields.is_empty()) {
            self.reject(DEVICE, &Why::UsesPayloadChoice);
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
                Stmt::Assign { target, value, .. } => {
                    self.use_expr(target, table);
                    self.use_expr(value, table);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.use_expr(cond, table);
                    self.use_stmts(then_body, table);
                    self.use_stmts(else_body, table);
                }
                Stmt::While { cond, body, .. } => {
                    self.use_expr(cond, table);
                    self.use_stmts(body, table);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.use_expr(start, table);
                    self.use_expr(end, table);
                    self.in_scope(std::slice::from_ref(var), |node| node.use_stmts(body, table));
                }
                Stmt::Match { scrutinee, arms, .. } => self.use_match(scrutinee, arms, table),
                Stmt::Defer { body, .. } => self.use_stmts(body, table),
                Stmt::Return { value: Some(expr), .. } | Stmt::Expr { expr, .. } => self.use_expr(expr, table),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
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
    pub(super) fn use_expr(&mut self, expr: &Expr, table: &SymbolTable) {
        match expr {
            Expr::IntLit(n, _) if !(i128::from(i32::MIN)..=i128::from(u32::MAX)).contains(n) => {
                self.use_named_type("Int");
            }
            Expr::FloatLit(v, _, _) if !v.is_finite() || v.abs() > f64::from(f32::MAX) => {
                self.use_named_type("Float");
            }
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) => {}
            Expr::StrLit(..) => self.use_named_type("String"),
            Expr::Var(name, _) => self.use_variant(name, table),
            Expr::UnitWrap { expr, unit, .. } => {
                self.types.insert(unit.clone());
                self.use_expr(expr, table);
            }
            Expr::Cast { expr, ty, .. } => {
                self.use_type(ty);
                self.use_expr(expr, table);
            }
            Expr::Unary { expr: inner, .. } if matches!(inner.as_ref(), Expr::IntLit(..)) => {
                match expr.integer_literal() {
                    Some(n) if (i128::from(i32::MIN)..=i128::from(i32::MAX)).contains(&n) => {}
                    Some(_) => self.use_named_type("Int"),
                    None => self.use_expr(inner, table),
                }
            }
            Expr::Unary { expr, .. }
            | Expr::Old { expr, .. }
            | Expr::FieldAccess { base: expr, .. } => self.use_expr(expr, table),
            Expr::Try { expr, .. } => {
                // A `match` over a payload choice once monomorphized.
                self.reject(DEVICE, &Why::UsesGenericType("Result".to_string()));
                self.use_expr(expr, table);
            }
            Expr::Binary { lhs, rhs, .. } => {
                self.use_expr(lhs, table);
                self.use_expr(rhs, table);
            }
            Expr::Call { callee, args, type_args, .. } => {
                type_args.iter().for_each(|ty| self.use_type(ty));
                // A closure-valued local shadowing a declared function keeps the edge (fail closed).
                if !self.fn_locals.contains_key(callee) || table.functions.contains_key(callee) {
                    self.use_call(callee, table);
                }
                args.iter().for_each(|arg| self.use_edit_captures(&arg.expr, table));
                self.use_call_args(callee, args, table);
            }
            Expr::MethodCall { receiver, method, args, .. } => {
                // `h.cb(x)` through a record's `Fn` field lowers like `(h.cb)(x)`: a run-time value.
                let field_fn = |ty: &TypeExpr| table.record_instance(ty).is_some_and(|(_, fields)| fields.iter().any(|f| f.name == *method && matches!(f.ty, TypeExpr::Fn { .. })));
                if let Expr::Var(name, _) = receiver.as_ref() && self.local_types.get(name).is_some_and(field_fn) {
                    self.reject(DEVICE, &Why::UsesPayloadChoice);
                } else {
                    self.reject(&TargetId::ALL, &Why::UsesInterface);
                }
                self.use_expr(receiver, table);
                for arg in args {
                    self.use_expr(&arg.expr, table);
                }
            }
            Expr::If { cond, then_body, else_body, .. } => {
                self.use_expr(cond, table);
                self.use_stmts(then_body, table);
                self.use_stmts(else_body, table);
            }
            Expr::ArrayLit { elements, .. } => {
                elements.iter().for_each(|e| self.use_value(e, table));
            }
            Expr::Match { scrutinee, arms, .. } => self.use_match(scrutinee, arms, table),
            // Anywhere but a direct call operand a closure is a first-class value.
            Expr::Closure { params, ret_type, effects, body, .. } => {
                self.reject(DEVICE, &Why::UsesPayloadChoice);
                self.use_edit_captures(expr, table);
                self.use_closure(params, ret_type, effects, body, table);
            }
            // Only a closure literal or a closure-valued local called in place is specialized
            // (`sal-mir` lowers `(f)(x)` as `f(x)`); any other callee is a run-time function value.
            Expr::CallExpr { callee, args, .. } => {
                if !self.is_static_fn(callee) {
                    self.reject(DEVICE, &Why::UsesPayloadChoice);
                }
                self.use_edit_captures(callee, table);
                self.use_operand(callee, table);
                args.iter().for_each(|arg| self.use_value(&arg.expr, table));
            }
        }
    }

    /// Records the evident type of a `let`: its annotation, else a record or choice constructor,
    /// a declared function's result, a cast, or the typed local it copies.
    fn bind_type(&mut self, name: &str, ty: Option<&TypeExpr>, value: &Expr, table: &SymbolTable) {
        let evident = ty.cloned().or_else(|| match value {
            Expr::Var(other, _) => self.local_types.get(other).cloned(),
            Expr::Call { callee, .. } if table.records.contains_key(callee) => Some(TypeExpr::named(callee)),
            Expr::Call { callee, .. } => table.variants_to_choice.get(callee).map(TypeExpr::named).or_else(|| table.functions.get(callee).map(|f| f.ret.clone())),
            Expr::Cast { ty, .. } => Some(ty.clone()),
            _ => None,
        });
        match evident {
            Some(ty) => self.local_types.insert(name.to_string(), ty),
            None => self.local_types.remove(name),
        };
    }

    // @sace-calls syntactic_captures, use_edit_param
    /// Mode A lowers a closure literal's `edit` captures to leading `edit` parameters of its lifted
    /// `__sal_closure_K` / `__sal_ho_N` helper, so each needs what an `edit` parameter of its type
    /// needs (Kotlin and JS reject scalars); a capture of no evident type counts as scalar.
    fn use_edit_captures(&mut self, expr: &Expr, table: &SymbolTable) {
        let Expr::Closure { params, body, .. } = expr else { return };
        for (name, mode) in syntactic_captures(params, body) {
            if mode == ParamMode::Edit {
                let ty = self.local_types.get(&name).cloned().unwrap_or_else(TypeExpr::unit);
                self.use_edit_param(&ty, table);
            }
        }
    }

    // @sace-calls reject
    // @sace-calls use_expr
    // @sace-calls use_variant
    // @sace-calls use_stmts
    // @sace-calls in_scope
    /// Statement and expression `match`: WGSL lowers neither.
    fn use_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], table: &SymbolTable) {
        self.reject(&[TargetId::Wgsl], &Why::UsesChoiceOrMatch);
        self.use_expr(scrutinee, table);
        for arm in arms {
            // Payload bindings are plain values within their arm.
            let bindings: &[String] = match &arm.pattern {
                Pattern::Variant { name, bindings } => {
                    self.use_variant(name, table);
                    bindings.as_slice()
                }
                _ => &[],
            };
            self.in_scope(bindings, |node| node.use_stmts(&arm.body, table));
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
        SymbolTargetReport { facts: self.facts, targets }
    }
}
