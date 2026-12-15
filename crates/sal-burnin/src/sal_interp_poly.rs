//! Phase 1.1.2 polymorphic helpers (`own` / `unbox`, the `Option` / `Result` helpers,
//! `hash`, `Slice<T>` / `StrSlice` views) and typed-container calls. Typed containers share
//! the legacy `Int` handles; the heap records their type arguments, which type the element
//! and key arguments of later calls.

use sal_core::ast::CallArg;
use sal_core::builtins::{ContainerOpSpec, ContainerRole};
use sal_core::checker::{builtin_fn_sig, poly_builtin_sig};
use sal_core::{TypeExpr, lookup_builtin};
use super::super::{Flow, Frame, Interpreter};
use super::call::static_type;
use crate::sal_interp::value::OwnBox;
use crate::sal_interp::{Eval, SalFault, Value, runtime};

impl Interpreter<'_> {
    /// A polymorphic helper; `unwrapOr` over a declared `Result` takes the checker's
    /// `unwrapOrResult` signature so its default is typed by the `Ok` type.
    // @sace-calls poly_builtin_sig
    // @sace-calls generic_args
    // @sace-calls poly_apply
    // @sace-calls static_type
    pub(super) fn poly_call(
        &mut self,
        frame: &mut Frame,
        name: &str,
        args: &[CallArg],
        type_args: &[TypeExpr],
        hint: Option<&TypeExpr>,
    ) -> Option<Flow> {
        let declared = args.first().and_then(|first| static_type(frame, &first.expr));
        let overload = match (name, declared) {
            ("unwrapOr", Some(TypeExpr::Generic { name: family, .. })) if family == "Result" => "unwrapOrResult",
            _ => name,
        };
        let sig = poly_builtin_sig(overload)?;
        Some(
            self.generic_args(frame, &sig, args, type_args, hint, &mut std::collections::BTreeMap::new())
                .and_then(|(values, _)| Ok(self.poly_apply(name, values)?)),
        )
    }

        /// Apply a helper to its evaluated arguments, moving them (an `own(...)` of a long chain
    /// must not copy it).
    // @sace-calls hash_value
    // @sace-calls list_items
    // @sace-calls into_inner
    // @sace-calls new
    fn poly_apply(&self, name: &str, args: Vec<Value>) -> Eval {
        let is = |value: &Value, variants: &[&str]| {
            matches!(value, Value::Choice(_, variant, _) if variants.contains(&variant.as_str()))
        };
        let payload = |value: Value| match value {
            Value::Choice(_, _, payload) => payload.into_iter().next().unwrap_or(Value::Unit),
            other => other,
        };
        let result = |variant: &str, value: Value| {
            Value::Choice("Result".into(), variant.into(), vec![value])
        };
        let mut args = args.into_iter();
        Ok(match (name, args.next(), args.next(), args.next()) {
            ("secret", Some(value), None, None) => Value::Secret(Box::new(value)),
            ("own", Some(value), None, None) => Value::Own(OwnBox::new(value)),
            ("unbox", Some(Value::Own(own)), None, None) => own.into_inner(),
            ("unbox", Some(value), None, None) => value,
            ("isSome" | "isNone" | "isOk" | "isErr", Some(value), None, None) => {
                Value::Bool(is(&value, &[name.strip_prefix("is").unwrap_or_default()]))
            }
            ("unwrapOr", Some(value), Some(default), None) => {
                if is(&value, &["Some", "Ok"]) { payload(value) } else { default }
            }
            ("okOr", Some(value), Some(err), None) => {
                if is(&value, &["Some"]) { result("Ok", payload(value)) } else { result("Err", err) }
            }
            ("withContext", Some(value), Some(context), None) => {
                if is(&value, &["Ok"]) { value } else { result("Err", context) }
            }
            ("hash", Some(value), None, None) => Value::UInt64(self.hash_value(&value)?),
            ("asSlice", Some(Value::List(items)), None, None) => Value::List(items),
            ("asSlice", Some(Value::Int(handle)), None, None) => Value::List(self.heap.list_items(handle)?),
            ("subSlice", Some(Value::List(items)), Some(start), Some(stop)) => {
                let (lo, hi) = view_range(items.len(), &start, &stop)?;
                Value::List(items.get(lo..hi).ok_or(SalFault::Bounds)?.to_vec())
            }
            ("sliceGet", Some(Value::List(items)), Some(index), None) => {
                items.into_iter().nth(view_index(&index)?).ok_or(SalFault::Bounds)?
            }
            ("sliceLength", Some(Value::List(items)), None, None) => count(items.len()),
            ("asStrSlice", Some(Value::String(text)), None, None) => Value::StrSlice(text.into_bytes()),
            ("strSubSlice", Some(Value::StrSlice(bytes)), Some(start), Some(stop)) => {
                let (lo, hi) = view_range(bytes.len(), &start, &stop)?;
                Value::StrSlice(bytes.get(lo..hi).ok_or(SalFault::Bounds)?.to_vec())
            }
            ("strSliceByteAt", Some(Value::StrSlice(bytes)), Some(index), None) => {
                Value::Int(i64::from(*bytes.get(view_index(&index)?).ok_or(SalFault::Bounds)?))
            }
            ("strSliceLength", Some(Value::StrSlice(bytes)), None, None) => count(bytes.len()),
            ("strSliceEquals", Some(Value::StrSlice(a)), Some(Value::StrSlice(b)), None) => {
                Value::Bool(a == b)
            }
            _ => return Err(runtime(format!("invalid arguments for `{name}`"))),
        })
    }

    /// A list / map / set / queue / pool builtin. Legacy handles keep the `Int` signature;
    /// a typed handle types its element (`value`) and key (`key`) arguments, and a typed
    /// constructor (`listNew<Int32>()` or an expected `List<Int32>`) records its types.
    // @sace-calls container_eval
    pub(super) fn container_call(
        &mut self,
        frame: &mut Frame,
        name: &str,
        args: &[CallArg],
        type_args: &[TypeExpr],
        hint: Option<&TypeExpr>,
    ) -> Option<Flow> {
        let spec = lookup_builtin(name)?;
        let container = spec.container?;
        builtin_fn_sig(name)?;
        let created = if type_args.is_empty() {
            match hint {
                Some(TypeExpr::Generic { name: hinted, args }) if hinted == container.family.name() => Some(args.clone()),
                _ => None,
            }
        } else {
            Some(type_args.to_vec())
        };
        Some(self.container_eval(frame, name, container, spec.handle.is_fresh(), args, created))
    }

    // @sace-calls container_types
    // @sace-calls set_container_types
    // @sace-calls argument
    // @sace-calls builtin
        // @sace-calls container_types
    // @sace-calls set_container_types
    // @sace-calls argument
    // @sace-calls builtin
    fn container_eval(
        &mut self,
        frame: &mut Frame,
        name: &str,
        container: ContainerOpSpec,
        is_fresh: bool,
        args: &[CallArg],
        created: Option<Vec<TypeExpr>>,
    ) -> Flow {
        let sig = builtin_fn_sig(name).ok_or_else(|| runtime(format!("unknown builtin {name}")))?;
        let mut types: Option<Vec<TypeExpr>> = None;
        let mut values = Vec::with_capacity(args.len());
        for ((i, arg), param) in args.iter().enumerate().zip(&sig.params) {
            let role = container.params.get(i).copied();
            let typed = match (role, &types) {
                (Some(ContainerRole::E), Some(types)) => types.last(),
                (Some(ContainerRole::K), Some(types)) => types.first(),
                _ => None,
            };
            let ty = typed.cloned().unwrap_or_else(|| param.ty.clone());
            let value = self.argument(frame, arg, param, &ty)?;
            if role == Some(ContainerRole::C)
                && let Value::Int(handle) = value
            {
                types = self.heap.container_types(handle).map(<[TypeExpr]>::to_vec);
            }
            values.push(value);
        }
        let result = self.builtin(name, &values)?;
        if is_fresh
            && let (Some(created), Value::Int(handle)) = (created, &result)
            && *handle > 0
        {
            self.heap.set_container_types(*handle, created);
        }
        Ok(result)
    }
}

fn count(len: usize) -> Value {
    Value::Int(i64::try_from(len).unwrap_or(i64::MAX))
}

/// A view index; negative or huge indices are out of bounds.
fn view_index(index: &Value) -> Eval<usize> {
    index
        .integer()
        .and_then(|n| usize::try_from(n).ok())
        .ok_or(SalFault::Bounds)
}

/// `start..stop` within a view of `len` elements, trapping unless `start <= stop <= len`.
fn view_range(len: usize, start: &Value, stop: &Value) -> Eval<(usize, usize)> {
    let (lo, hi) = (view_index(start)?, view_index(stop)?);
    if lo <= hi && hi <= len { Ok((lo, hi)) } else { Err(SalFault::Bounds) }
}
