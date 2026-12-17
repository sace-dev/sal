//! Calls: user functions (generic ones instantiate their parameter types so untyped literal
//! arguments take the instantiated type), record and choice constructors (generic ones and
//! the built-in `Some` / `None` / `Ok` / `Err` included), polymorphic helpers, typed
//! containers, and plain runtime builtins.

use super::super::{Bindings, Flow, Frame, Interpreter};
use super::closures::{return_closures, sync_closures};
use crate::sal_interp::ops::{type_name, type_of};
use crate::sal_interp::{Value, runtime};
use sal_core::ast::{CallArg, FnSig, Param};
use sal_core::checker::builtin_fn_sig;
use sal_core::{Expr, Field, Item, ParamMode, TypeExpr};
use std::collections::BTreeMap;

/// Type-parameter bindings of one generic instantiation.
pub(super) type Subst = BTreeMap<String, TypeExpr>;

impl Interpreter<'_> {
    // @sace-calls fields
    // @sace-calls invoke
    // @sace-calls generic_args
    // @sace-calls arguments
    // @sace-calls builtin
    // @sace-calls std_ctor
    // @sace-calls poly_call
    // @sace-calls container_call
    // @sace-calls array_set
    // @sace-calls assert_eq
    // @sace-calls instance
    // @sace-calls call_local_closure
    // @sace-calls sync_closures
    // @sace-calls return_closures
    // @sace-calls slice_set
    // @sace-calls items
    pub(super) fn call(
        &mut self,
        frame: &mut Frame,
        name: &str,
        args: &[CallArg],
        type_args: &[TypeExpr],
        hint: Option<&TypeExpr>,
    ) -> Flow {
        // @sace-calls eval_spec
        if name.starts_with("$spec.") { return self.eval_spec(frame, name, args); }
        // Type arguments written in a generic body (`listNew<a>()`) name this instantiation's.
        let type_args: Vec<TypeExpr> = type_args.iter().map(|ty| ty.substitute(&frame.subst)).collect();
        let type_args = type_args.as_slice();
        if let Some(result) = self.call_local_closure(frame, name, args) {
            return result;
        }
        for item in &self.module.items {
            match item {
                Item::Record(record) if record.name == name => {
                    let subst = instance(&record.type_params, type_args, hint, name);
                    return self
                        .fields(frame, &record.fields, args, subst)
                        .map(|fields| Value::Record(name.into(), fields));
                }
                Item::Choice(choice) => {
                    if let Some(variant) = choice.variants.iter().find(|v| v.name == name) {
                        let subst = instance(&choice.type_params, type_args, hint, &choice.name);
                        let mut fields = self.fields(frame, &variant.fields, args, subst)?;
                        let payload = variant
                            .fields
                            .iter()
                            .filter_map(|f| fields.remove(&f.name))
                            .collect();
                        return Ok(Value::Choice(choice.name.clone(), name.into(), payload));
                    }
                }
                Item::Fn(f) if f.sig.name == name => {
                    let mut windows = BTreeMap::new();
                    let (mut values, subst) = self.generic_args(frame, &f.sig, args, type_args, hint, &mut windows)?;
                    sync_closures(frame, &mut values);
                    let (mut value, mut params) = self.invoke(f, values, subst)?;
                    return_closures(frame, args, &f.sig.params, &mut params, None, &mut value);
                    for (arg, param) in args.iter().zip(&f.sig.params) {
                        if let Some(window) = windows.get(&param.name) {
                            let Some(Value::List(items)) = params.get(&param.name) else {
                                return Err(runtime("missing edit slice").into());
                            };
                            let dest = window.items(frame)?;
                            if items.len() != dest.len() {
                                return Err(runtime("edit slice was resized").into());
                            }
                            dest.clone_from_slice(items);
                        } else if param.mode == ParamMode::Edit {
                            *frame.place(&arg.expr)? = params
                                .get(&param.name)
                                .ok_or_else(|| runtime("missing edit parameter"))?
                                .clone();
                        }
                    }
                    return Ok(value);
                }
                Item::ExternFn(sig) if sig.name == name => {
                    let values = self.arguments(frame, sig, args)?;
                    return self.builtin(name, &values);
                }
                _ => {}
            }
        }
        if let Some(result) = self.std_ctor(frame, name, args, hint) {
            return result;
        }
        if name == "sliceSet" {
            return self.slice_set(frame, args);
        }
        if let Some(result) = self.poly_call(frame, name, args, type_args, hint) {
            return result;
        }
        if let Some(result) = self.container_call(frame, name, args, type_args, hint) {
            return result;
        }
        if name == "arraySet" {
            return self.array_set(frame, args);
        }
        if let ("assertEq", [lhs, rhs]) = (name, args) {
            return self.assert_eq(frame, &lhs.expr, &rhs.expr);
        }
        if let ("min" | "max" | "wrappingAdd" | "wrappingSub" | "wrappingMul", [a, b]) = (name, args) {
            let hint = hint.filter(|t| sal_core::IntWidth::from_type_name(type_name(t)).is_some());
            let (x, y) = if hint.is_none() && a.expr.is_untyped_numeric() && !b.expr.is_untyped_numeric() {
                let y = self.expr(frame, &b.expr, None)?;
                (self.expr(frame, &a.expr, type_of(&y).as_ref())?, y)
            } else {
                let x = self.expr(frame, &a.expr, hint)?;
                (x.clone(), self.expr(frame, &b.expr, type_of(&x).as_ref())?)
            };
            if name.starts_with("wrapping") { return self.builtin(name, &[x, y]); }
            let (Some(left), Some(right)) = (x.ordered_integer(), y.ordered_integer()) else {
                return Err(runtime("integer extrema require integer operands").into());
            };
            return Ok(if (left <= right) == (name == "min") { x } else { y });
        }
        // The expected integer type types an untyped value literal; the count follows it.
        if let ("rotateLeft" | "rotateRight", [value, count]) = (name, args) {
            let hint = hint.filter(|t| sal_core::IntWidth::from_type_name(type_name(t)).is_some());
            let value = self.expr(frame, &value.expr, hint)?;
            let count = self.expr(frame, &count.expr, type_of(&value).as_ref())?;
            return self.builtin(name, &[value, count]);
        }
        // @sace-calls float_math_call
        if let Some(spec) = sal_core::builtins::float_math::float_math(name) { return self.float_math_call(frame, name, spec, args); }
        let values = if let Some(sig) = builtin_fn_sig(name) {
            self.arguments(frame, &sig, args)?
        } else {
            args.iter().map(|arg| self.expr(frame, &arg.expr, None)).collect::<Flow<Vec<_>>>()?
        };
        self.builtin(name, &values)
    }

    /// `Some(x)` / `Ok(x)` / `Err(e)` / `None`: the payload takes its type from the expected
    /// `Option<T>` / `Result<T, E>`.
    // @sace-calls operand
    /// Evaluate a pure `f32*`/`f64*` float-math builtin; `gpuSample*` has no CPU meaning.
    fn float_math_call(
        &mut self,
        frame: &mut Frame,
        name: &str,
        spec: sal_core::builtins::float_math::FloatMathSpec,
        args: &[CallArg],
    ) -> Flow {
        let ty = TypeExpr::named(spec.ty());
        let values = args.iter().map(|arg| self.expr(frame, &arg.expr, Some(&ty))).collect::<Flow<Vec<_>>>()?;
        match (spec.op.is_gpu_sample(), values.as_slice()) {
            (false, [Value::Float32(a), rest @ ..]) => Ok(Value::Float32(spec.op.eval_f32(*a, match rest { [Value::Float32(b)] => *b, _ => 0.0 }))),
            (false, [Value::Float64(a), rest @ ..]) => Ok(Value::Float64(spec.op.eval_f64(*a, match rest { [Value::Float64(b)] => *b, _ => 0.0 }))),
            _ => Err(runtime(format!("`{name}` needs float operands on a CPU target")).into()),
        }
    }

    fn std_ctor(
        &mut self,
        frame: &mut Frame,
        name: &str,
        args: &[CallArg],
        hint: Option<&TypeExpr>,
    ) -> Option<Flow> {
        let (choice, slot) = match name {
            "Some" => ("Option", 0),
            "Ok" => ("Result", 0),
            "Err" => ("Result", 1),
            "None" => return Some(Ok(Value::Choice("Option".into(), name.into(), Vec::new()))),
            _ => return None,
        };
        let payload_hint = match hint {
            Some(TypeExpr::Generic { name, args }) if matches!(name.as_str(), "Option" | "Result") => {
                args.get(slot)
            }
            _ => None,
        };
        if name == "Ok" && args.is_empty() && payload_hint == Some(&TypeExpr::unit()) {
            return Some(Ok(Value::Choice(choice.into(), name.into(), vec![Value::Unit])));
        }
        let [arg] = args else {
            return Some(Err(runtime(format!("`{name}` takes one payload")).into()));
        };
        let payload = self.operand(frame, arg, false, payload_hint);
        Some(payload.map(|value| Value::Choice(choice.into(), name.into(), vec![value])))
    }

    /// Arguments of a (possibly generic) signature and the instantiation they determine:
    /// explicit type arguments, then the expected result type, then each argument's declared
    /// type or evaluated value bind the type parameters, left to right as in the checker, so
    /// later untyped literals take the instantiated type.
    // @sace-calls edit_window
    // @sace-calls items
    // @sace-calls argument
    // @sace-calls bind_type
    // @sace-calls bind_value
    // @sace-calls static_type
    pub(super) fn generic_args<'a>(
        &mut self,
        frame: &mut Frame,
        sig: &FnSig,
        args: &'a [CallArg],
        type_args: &[TypeExpr],
        hint: Option<&TypeExpr>,
        windows: &mut BTreeMap<String, super::window::Window<'a>>,
    ) -> Flow<(Vec<Value>, Subst)> {
        if sig.type_params.is_empty() && !sig.params.iter().any(|p| p.mode == ParamMode::Edit) {
            return Ok((self.arguments(frame, sig, args)?, Subst::new()));
        }
        let mut subst: Subst = sig.type_params.iter().cloned().zip(type_args.iter().cloned()).collect();
        if let Some(hint) = hint {
            bind_type(&sig.ret, hint, &mut subst);
        }
        let mut values = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(&sig.params) {
            if let Some(declared) = static_type(frame, &arg.expr) {
                bind_type(&param.ty, &declared, &mut subst);
            }
            let value = if param.mode == ParamMode::Edit && matches!(&param.ty, TypeExpr::Generic { name, .. } if name == "Slice") {
                let window = self.edit_window(frame, &arg.expr)?;
                let value = Value::List(window.items(frame)?.to_vec());
                windows.insert(param.name.clone(), window);
                value
            } else {
                self.argument(frame, arg, param, &param.ty.substitute(&subst))?
            };
            self.bind_value(&param.ty, &value, &mut subst);
            values.push(value);
        }
        Ok((values, subst))
    }

    /// Bind the type parameters of `pattern` from a runtime value: its scalar type, the
    /// payload of an `Option` / `Result` / `Own` / `Secret` / array / slice, the fields of a
    /// user generic record or choice, or a typed container's recorded type arguments.
    // @sace-calls get
    // @sace-calls value_type
    // @sace-calls bind_type
    // @sace-calls container_types
    // @sace-calls instance_fields
    fn bind_value(&self, pattern: &TypeExpr, value: &Value, subst: &mut Subst) {
        match (pattern, value) {
            (TypeExpr::Named(param), _) if pattern.is_type_param() => {
                if !subst.contains_key(param)
                    && let Some(ty) = value_type(value)
                {
                    subst.insert(param.clone(), ty);
                }
            }
            (TypeExpr::Generic { name, args }, _) => match (name.as_str(), args.as_slice(), value) {
                ("Own", [inner], Value::Own(own)) => self.bind_value(inner, own.get(), subst),
                ("Secret", [inner], Value::Secret(v)) => self.bind_value(inner, v, subst),
                ("Option" | "Result", [ok, ..], Value::Choice(_, variant, payload))
                    if matches!(variant.as_str(), "Some" | "Ok") =>
                {
                    payload.iter().for_each(|v| self.bind_value(ok, v, subst));
                }
                ("Result", [_, err], Value::Choice(_, variant, payload)) if variant == "Err" => {
                    payload.iter().for_each(|v| self.bind_value(err, v, subst));
                }
                ("Slice", [elem], Value::List(items)) => {
                    items.iter().take(1).for_each(|v| self.bind_value(elem, v, subst));
                }
                ("List" | "Map" | "Set" | "Queue" | "Pool", _, Value::Int(handle)) => {
                    if let Some(types) = self.heap.container_types(*handle) {
                        bind_type(pattern, &TypeExpr::Generic { name: name.clone(), args: types.to_vec() }, subst);
                    }
                }
                (_, _, Value::Record(..) | Value::Choice(..)) => {
                    for (field_ty, field) in self.instance_fields(name, args, value) {
                        self.bind_value(&field_ty, field, subst);
                    }
                }
                _ => {}
            },
            (TypeExpr::Array { elem, .. }, Value::List(items)) => {
                items.iter().take(1).for_each(|v| self.bind_value(elem, v, subst));
            }
            _ => {}
        }
    }

    /// The declared field types of user generic `name<args>` paired with `value`'s fields
    /// (a record's, or the active variant's payload).
    fn instance_fields<'v>(&self, name: &str, args: &[TypeExpr], value: &'v Value) -> Vec<(TypeExpr, &'v Value)> {
        let bind = |params: &[String]| -> Subst { params.iter().cloned().zip(args.iter().cloned()).collect() };
        for item in &self.module.items {
            match (item, value) {
                (Item::Record(r), Value::Record(n, fields)) if r.name == name && n == name => {
                    let subst = bind(&r.type_params);
                    return r.fields.iter().filter_map(|f| Some((f.ty.substitute(&subst), fields.get(&f.name)?))).collect();
                }
                (Item::Choice(c), Value::Choice(n, variant, payload)) if c.name == name && n == name => {
                    let subst = bind(&c.type_params);
                    let fields = c.variants.iter().find(|v| v.name == *variant).map(|v| v.fields.as_slice()).unwrap_or_default();
                    return fields.iter().map(|f| f.ty.substitute(&subst)).zip(payload).collect();
                }
                _ => {}
            }
        }
        Vec::new()
    }

    // @sace-calls argument
    pub(super) fn arguments(&mut self, frame: &mut Frame, sig: &FnSig, args: &[CallArg]) -> Flow<Vec<Value>> {
        args.iter()
            .zip(&sig.params)
            .map(|(arg, param)| self.argument(frame, arg, param, &param.ty))
            .collect()
    }

    // @sace-calls operand
    pub(super) fn argument(&mut self, frame: &mut Frame, arg: &CallArg, param: &Param, ty: &TypeExpr) -> Flow {
        self.operand(frame, arg, param.mode == ParamMode::Take, Some(ty))
    }

    /// One argument or constructor field: a `take` of a variable or field (by the parameter
    /// mode or written at the call) moves it out of its place instead of copying it.
    // @sace-calls step
    // @sace-calls place
    // @sace-calls expr
    fn operand(&mut self, frame: &mut Frame, arg: &CallArg, take: bool, ty: Option<&TypeExpr>) -> Flow {
        if (take || arg.mode == ParamMode::Take)
            && matches!(arg.expr, Expr::Var(..) | Expr::FieldAccess { .. })
        {
            self.step()?;
            return Ok(std::mem::replace(frame.place(&arg.expr)?, Value::Unit));
        }
        self.expr(frame, &arg.expr, ty)
    }

    // @sace-calls bind_value
    // @sace-calls operand
    fn fields(&mut self, frame: &mut Frame, fields: &[Field], args: &[CallArg], mut subst: Subst) -> Flow<Bindings> {
        let mut out = Bindings::new();
        for (i, arg) in args.iter().enumerate() {
            let field = match &arg.name {
                Some(name) => fields.iter().find(|field| field.name == *name),
                None => fields.get(i),
            }
            .ok_or_else(|| runtime("unknown constructor field"))?;
            let value = self.operand(frame, arg, false, Some(&field.ty.substitute(&subst)))?;
            self.bind_value(&field.ty, &value, &mut subst);
            out.insert(field.name.clone(), value);
        }
        Ok(out)
    }
    /// `receiver.method(args)` calls the closure the record field `receiver.method` holds,
    /// exactly like `(receiver.method)(args)`; any other method is an unbound host method. A
    /// place receiver is only peeked here, so every receiver is evaluated once, by the call.
    // @sace-calls closure_expr
    pub(super) fn method_call(&mut self, frame: &mut Frame, receiver: &Expr, method: &str, args: &[CallArg], hint: Option<&TypeExpr>) -> Flow {
        let span = receiver.span();
        let field = Expr::FieldAccess { base: Box::new(receiver.clone()), field: method.to_string(), span };
        if receiver.root_var().is_some() && !matches!(frame.place(&field), Ok(Value::Closure(_))) {
            return Err(runtime("unbound host method").into());
        }
        self.closure_expr(frame, &Expr::CallExpr { callee: Box::new(field), args: args.to_vec(), span }, hint)
    }
}

/// Bindings a constructor of declaration `name` gets from `Box<Int32>(...)` or an expected
/// `Box<Int32>`.
fn instance(params: &[String], type_args: &[TypeExpr], hint: Option<&TypeExpr>, name: &str) -> Subst {
    let args = match hint {
        _ if !type_args.is_empty() => type_args,
        Some(TypeExpr::Generic { name: hinted, args }) if hinted == name => args.as_slice(),
        _ => &[],
    };
    params.iter().cloned().zip(args.iter().cloned()).collect()
}

/// Bind the type parameters of `pattern` against a concrete type.
fn bind_type(pattern: &TypeExpr, concrete: &TypeExpr, subst: &mut Subst) {
    match (pattern, concrete) {
        (TypeExpr::Named(param), _) if pattern.is_type_param() => {
            subst.entry(param.clone()).or_insert_with(|| concrete.clone());
        }
        (TypeExpr::Generic { name: a, args: pa }, TypeExpr::Generic { name: b, args: ca }) if a == b => {
            pa.iter().zip(ca).for_each(|(p, c)| bind_type(p, c, subst));
        }
        (TypeExpr::Array { elem: p, .. }, TypeExpr::Array { elem: c, .. }) => bind_type(p, c, subst),
        _ => {}
    }
}

/// The declared type of an argument: a typed parameter or `let`, or a cast.
pub(super) fn static_type(frame: &Frame, expr: &Expr) -> Option<TypeExpr> {
    match expr {
        Expr::Var(name, _) => frame.types.get(name).cloned(),
        Expr::Cast { ty, .. } => Some(ty.clone()),
        _ => None,
    }
}

/// The concrete type a value witnesses for literal typing (records by name).
fn value_type(value: &Value) -> Option<TypeExpr> {
    match value {
        Value::Record(name, _) => Some(TypeExpr::named(name.clone())),
        Value::String(_) => Some(TypeExpr::named("String")),
        Value::Bool(_) => Some(TypeExpr::named("Bool")),
        _ => type_of(value),
    }
}
