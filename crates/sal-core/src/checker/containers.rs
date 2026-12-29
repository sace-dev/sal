//! Typed deterministic containers (`List<T>`, `Map<K, V>`, `Set<T>`, `Queue<T>`, `Pool<T>`
//! with `Id<T>` handles) over the same runtime builtins as the untyped Phase 0 `Int`
//! handles. A call is typed when its container argument has a container type, or when a
//! constructor gets type arguments (`listNew<Int32>()`) or a container context
//! (`let xs: List<Int32> = listNew()`); every other call keeps the legacy `Int` signature.

use super::FnChecker;
use crate::ast::{CallArg, Expr, FnSig, Param, ParamMode, Span, TypeExpr, Visibility};
use crate::builtins::ContainerRole::{self, C};
use crate::builtins::types::container_role_type;
use crate::builtins::lookup_builtin;

/// `(container family, parameter roles, result role)` of typed container builtin `name`.
fn typed_entry(name: &str) -> Option<(&'static str, &'static [ContainerRole], ContainerRole)> {
    lookup_builtin(name)?.container.map(|op| (op.family.name(), op.params, op.ret))
}

/// A container builtin: every function-typed argument it takes is an element or value it
/// stores, never a callback it only calls.
// @sace-calls typed_entry
pub(super) fn is_container_builtin(name: &str) -> bool {
    typed_entry(name).is_some()
}

impl<'a> FnChecker<'a> {
    /// The typed container a call operates on, if it is a typed call at all.
    // @sace-calls probe_type
    fn typed_container(
        &mut self,
        family: &str,
        roles: &[ContainerRole],
        type_args: &[TypeExpr],
        args: &[CallArg],
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if roles.first() == Some(&C) {
            let ty = self.probe_type(&args.first()?.expr)?;
            return matches!(&ty, TypeExpr::Generic { name, .. } if name == family).then_some(ty);
        }
        if !type_args.is_empty() {
            return Some(TypeExpr::Generic { name: family.to_string(), args: type_args.to_vec() });
        }
        match expected {
            Some(ty @ TypeExpr::Generic { name, .. }) if name == family => Some(ty.clone()),
            _ => None,
        }
    }

    /// Typed container builtins; `None` for a legacy untyped `Int`-handle call.
    // @sace-calls check_legacy_handle
    // @sace-calls typed_entry
    // @sace-calls typed_container
    // @sace-calls container_role_type
    // @sace-calls check_handle_mutation
    pub(super) fn check_container_call(
        &mut self,
        callee: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<Option<TypeExpr>> {
        let (family, roles, ret) = typed_entry(callee)?;
        let Some(container) = self.typed_container(family, roles, type_args, args, expected) else {
            self.check_legacy_handle(callee, family, roles, args);
            return None;
        };
        if !type_args.is_empty() && roles.first() == Some(&C) {
            self.push(span, format!("only container constructors take type arguments, not `{callee}`"), None);
        }
        if !self.table.is_valid_type(&container) {
            self.push(span, format!("invalid container type `{container}` for `{callee}`"), None);
            return Some(None);
        }
        if let Some(why) = self.table.type_wf_violation(&container) {
            self.push(span, why, None);
            return Some(None);
        }
        // Every variable the container operand may evaluate to (`if c xs else ys end`,
        // `xs as List<Int>`) must be writable and free of live slices before it is mutated or
        // dropped.
        self.check_handle_mutation(callee, args, span);
        let spec = lookup_builtin(callee)?;
        let sig = FnSig {
            name: callee.to_string(),
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: Vec::new(),
            params: roles
                .iter()
                .zip(spec.params)
                .map(|(&role, (name, _))| Param {
                    mode: ParamMode::Read,
                    name: (*name).to_string(),
                    ty: container_role_type(role, &container),
                    default: None, span,
                })
                .collect(),
            ret: container_role_type(ret, &container),
            effects: super::effects_from(spec.effects),
            namespace: Vec::new(),
            visibility: Visibility::Public,
            span,
        };
        Some(self.check_call_against_sig(&sig, args, span, None))
    }

    /// A legacy untyped call operates on a raw `Int` handle, which must be an immutable local
    /// bound directly by an untyped constructor of the same family in this function
    /// (`let xs = listNew()`): any other `Int` (a parameter, a result, arithmetic) could
    /// forge or alias another container's handle, typed ones included.
    fn check_legacy_handle(&mut self, callee: &str, family: &str, roles: &[ContainerRole], args: &[CallArg]) {
        let Some(first) = args.first().filter(|_| roles.first() == Some(&C)) else { return };
        let legit = matches!(&first.expr, Expr::Var(name, _)
            if self.locals.get(name).and_then(|b| self.legacy_handles.get(&b.id)) == Some(&family));
        let int_like = self.probe_type(&first.expr).is_some_and(|t| self.table.types_equal(&t, &TypeExpr::named("Int")));
        if !legit && int_like {
            self.push(
                first.span,
                format!("`{callee}` needs a typed `{family}<T>` container or an untyped `{family}` handle bound by `let` from its constructor in this function; a raw `Int` could forge or alias another container's handle"),
                Some(format!("declare the container as `{family}<...>` and pass it with that type")),
            );
        }
    }

    /// Records `let name = value` as a legacy untyped handle when `value` is an untyped
    /// container constructor call or another such handle and the binding is immutable.
    // @sace-calls typed_entry
    pub(super) fn note_legacy_handle(&mut self, name: &str, mutable: bool, value: &Expr) {
        let int = TypeExpr::named("Int");
        let Some(id) = self.locals.get(name).filter(|b| !mutable && self.table.types_equal(&b.ty, &int)).map(|b| b.id) else {
            return;
        };
        let family = match value {
            Expr::Call { callee, type_args, .. }
                if type_args.is_empty() && !self.table.functions.contains_key(callee) && !self.locals.contains_key(callee) =>
            {
                typed_entry(callee).filter(|(_, _, ret)| *ret == C).map(|(family, ..)| family)
            }
            Expr::Var(src, _) => self.locals.get(src).and_then(|b| self.legacy_handles.get(&b.id)).copied(),
            _ => None,
        };
        if let Some(family) = family {
            self.legacy_handles.insert(id, family);
        }
    }
}
