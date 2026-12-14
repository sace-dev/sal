//! Call classification: which backends lower each runtime, polymorphic and intrinsic builtin,
//! mirroring the fail-closed rejections in `sal-codegen`, and closure attribution.
//!
//! Closures follow `sal-mir`: a closure literal passed straight to a call, or a `Fn` parameter,
//! is statically specialized into a `__sal_closure_N` helper and lowers on every target that
//! lowers its contents. A first-class function value (returned, stored in a field, element or
//! type argument, or bound to a local) is defunctionalized into a payload `choice` (plus
//! `Own<Env>` when it owns heap captures), which the WGSL and ST subsets reject.

use super::scan::Node;
use super::{CapabilityTier, DEVICE, TargetId, TargetIncompatibilityReason as Why};
use crate::ast::{CallArg, EffectSet, Expr, FnParamType, Param, ParamMode, Stmt, TypeExpr};
use crate::builtins::lookup_builtin;
use crate::checker::SymbolTable;
use crate::checker::generic_calls::poly_builtin_sig;

/// Phase 1.1.1 bit, fixed-array and assertion intrinsics that every backend lowers.
const INTRINSICS: &[&str] =
    &["rotateLeft", "rotateRight", "wrappingAdd", "wrappingSub", "wrappingMul", "arrayGet", "arraySet", "arrayLength", "assert", "assertEq"];

/// Every target but Native, the only one that links the SAL heap runtime.
const NOT_NATIVE: &[TargetId] = &[
    TargetId::Wasm, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js,
    TargetId::Wgsl, TargetId::St,
];

/// Whether a backend lowers a runtime builtin.
fn lowers_builtin(target: TargetId, name: &str) -> bool {
    let decimal = name.starts_with("decimal");
    let text = matches!(
        name,
        "stringLength" | "stringEquals" | "stringConcat" | "bytesLength" | "bytesGet"
    );
    // UTF-8 text builtins lowered next to the `Slice<T>` views (`emit/p112_views.rs`).
    let view_text = matches!(name, "stringEquals" | "stringLength" | "stringByteAt");
    match target {
        TargetId::Native => true,
        TargetId::Wasm | TargetId::C11 => decimal,
        TargetId::Rust => decimal || view_text,
        TargetId::Swift | TargetId::Kotlin => decimal || text || view_text,
        TargetId::Js => view_text,
        TargetId::Wgsl | TargetId::St => false,
    }
}

/// Targets that reject a Phase 1.1.2 polymorphic builtin once the module is monomorphized.
///
/// The `Option` / `Result` helpers become `match`es over payload choices, structural `hash`
/// folds 64-bit wrapping words, and `Slice<T>` views need array references: the WGSL and ST
/// subsets lower none of them. `secret` follows `Secret<T>` (Native and WASM peel it; source
/// emitters fail closed). `own` / `unbox` and the `StrSlice` builtins need the heap runtime.
fn poly_builtin_rejects(callee: &str) -> &'static [TargetId] {
    match callee {
        "secret" => super::EMITTED,
        "isSome" | "isNone" | "isOk" | "isErr" | "unwrapOr" | "unwrapOrResult" | "okOr"
        | "withContext" | "hash" | "asEditSlice" | "subSliceEdit" | "sliceSet" | "asSlice" | "subSlice" | "sliceGet" | "sliceLength" => DEVICE,
        _ => NOT_NATIVE,
    }
}

/// Whether C11 and WASM can view elements of type `ty` through a `Slice<T>` (non-`Decimal`
/// scalars; nominal units fail closed because their base is not resolved here).
pub(super) fn is_view_scalar(ty: &TypeExpr) -> bool {
    matches!(
        ty,
        TypeExpr::Named(n) if matches!(
            n.as_str(),
            "Int" | "Int8" | "Int16" | "Int32" | "Int64" | "UInt8" | "UInt16" | "UInt32"
                | "UInt64" | "Int128" | "UInt128" | "Bool" | "Float" | "Float32" | "Float64"
        )
    )
}

impl Node {
    // @sace-calls reject
    // @sace-calls use_variant
    // @sace-calls use_builtin
    // @sace-calls use_effect
    // @sace-calls use_named_type
    // @sace-calls poly_builtin_sig
    // @sace-calls poly_builtin_rejects
    pub(super) fn use_call(&mut self, callee: &str, table: &SymbolTable) {
        if table.records.contains_key(callee) {
            self.types.insert(callee.to_string());
        } else if table.variants_to_choice.contains_key(callee) {
            self.use_variant(callee, table);
        } else if table.functions.contains_key(callee) {
            self.calls.insert(callee.to_string());
        } else if matches!(callee, "Some" | "None" | "Ok" | "Err") {
            let name = if matches!(callee, "Some" | "None") { "Option" } else { "Result" };
            self.reject(DEVICE, &Why::UsesGenericType(name.to_string()));
        } else if let Some(sig) = poly_builtin_sig(callee) {
            for effect in &sig.effects.effects {
                self.use_effect(effect);
            }
            // Structural `hash` folds 64-bit words.
            if callee == "hash" {
                self.use_named_type("UInt64");
            }
            self.reject(poly_builtin_rejects(callee), &Why::UsesBuiltin(callee.to_string()));
        } else if INTRINSICS.contains(&callee) {
            // Lowered by every backend; operand types are checked via their declarations.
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
    /// A function or closure parameter; a `Fn`-typed one becomes a closure-valued local.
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
    // @sace-calls reject
    /// Track whether a `let` binds a function value, so a later call through it is indirect. A
    /// function value bound to a local is first-class data: a payload `choice` on WGSL and ST.
    pub(super) fn bind_local(&mut self, name: &str, ty: Option<&TypeExpr>, value: &Expr, table: &SymbolTable) {
        let bound = match ty {
            Some(ty @ TypeExpr::Fn { .. }) => FnValue::Yes(Some(ty.clone())),
            Some(_) => FnValue::No,
            None => self.fn_value(value, table),
        };
        if let FnValue::Yes(ty) = bound {
            self.reject(DEVICE, &Why::UsesPayloadChoice);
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
    // @sace-calls reject
    // @sace-calls use_expr
    /// An expression whose value may be stored: a function value there is a payload `choice`.
    pub(super) fn use_value(&mut self, expr: &Expr, table: &SymbolTable) {
        if matches!(self.fn_value(expr, table), FnValue::Yes(_)) {
            self.reject(DEVICE, &Why::UsesPayloadChoice);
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
                params: params.iter().map(|p| FnParamType { mode: p.mode, ty: p.ty.clone() }).collect(),
                ret: ret_type.clone(),
                effects: effects.clone(),
                once: false,
            })),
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
            Expr::If { then_body, else_body, .. } => any(vec![tail(then_body), tail(else_body)]),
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
