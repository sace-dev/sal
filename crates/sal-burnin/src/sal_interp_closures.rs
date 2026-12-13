//! Closures: capture analysis, creation, and invocation.
//!
//! A closure copies the outer values its body reads (mutable value semantics) and records the
//! outer names it captures by `edit` (assigns, or passes as `edit`). Calls made from the frame
//! that created a non-escaping closure, and calls through a closure passed down as an argument
//! or captured by another closure, write those `edit` captures back to that frame; a closure
//! that escapes through a return (inside any container) keeps them as private state. A
//! `FnOnce` closure (or one that `take`s a capture) traps when any copy of it is called a
//! second time.

#[path = "sal_interp_capture.rs"]
mod capture;

use super::super::{Bindings, Exit, Flow, Frame, Interpreter, Types};
use capture::CaptureWalk;
use crate::sal_interp::value::{Closure, ClosureCode};
use crate::sal_interp::{SalFault, Value, runtime};
use sal_core::ast::{CallArg, Param};
use sal_core::ast::Span;
use sal_core::{Expr, ParamMode, Stmt, TypeExpr};
use std::sync::Arc;

impl Interpreter<'_> {
    /// A fresh id from one monotonic counter: every frame activation and every single-use
    /// closure gets its own, and no id is ever handed out twice, so a closure's recorded origin
    /// can only match the very activation that created it.
    pub(in super::super) fn alloc_frame_id(&mut self) -> u64 {
        self.next_frame_id = self.next_frame_id.saturating_add(1);
        self.next_frame_id
    }

    /// `Expr::Closure` builds a closure value; `Expr::CallExpr` calls one.
    // @sace-calls make_closure
    // @sace-calls call_expr
    pub(super) fn closure_expr(&mut self, frame: &mut Frame, expr: &Expr, hint: Option<&TypeExpr>) -> Flow {
        match expr {
            Expr::Closure { params, ret_type, body, .. } => Ok(self.make_closure(frame, params, ret_type, body, hint)),
            Expr::CallExpr { callee, args, .. } => self.call_expr(frame, callee, args),
            _ => Err(runtime("expected a closure expression").into()),
        }
    }

    /// Captures the body's free variables that the current frame binds: `edit` and read
    /// captures are copied, `take` captures are moved out (and make the closure single-use).
    // @sace-calls stmts
    // @sace-calls scope_slot
    // @sace-calls alloc_frame_id
    fn make_closure(&mut self, frame: &mut Frame, params: &[Param], ret: &TypeExpr, body: &[Stmt], hint: Option<&TypeExpr>) -> Value {
        let mut walk = CaptureWalk::new(self.module, params);
        walk.stmts(body);
        let mut env = Bindings::new();
        let mut types = Types::new();
        for name in walk.reads.iter().chain(&walk.edits).chain(&walk.takes) {
            if env.contains_key(name) {
                continue;
            }
            // Names the frame does not bind are functions or constants, not captures.
            let Some(slot) = scope_slot(frame, name) else { continue };
            let value = if walk.takes.contains(name) { std::mem::replace(slot, Value::Unit) } else { slot.clone() };
            env.insert(name.clone(), value);
            if let Some(ty) = frame.types.get(name) {
                types.insert(name.clone(), ty.clone());
            }
        }
        let once = matches!(hint, Some(TypeExpr::Fn { once: true, .. })) || walk.takes.iter().any(|name| env.contains_key(name));
        // Copies of the closure share this id, so the single use is shared too.
        let once_id = once.then(|| self.alloc_frame_id());
        let edits = walk.edits.into_iter().filter(|name| env.contains_key(name)).collect();
        let code = ClosureCode {
            params: params.to_vec(),
            body: body.to_vec(),
            ret: ret.substitute(&frame.subst),
            subst: frame.subst.clone(),
            types,
        };
        Value::Closure(Box::new(Closure { env, edits, code: Arc::new(code), once_id, origin: Some(frame.id) }))
    }

    // @sace-calls call_closure_place
    // @sace-calls invoke_closure
    fn call_expr(&mut self, frame: &mut Frame, callee: &Expr, args: &[CallArg]) -> Flow {
        if matches!(callee, Expr::Var(..) | Expr::FieldAccess { .. }) && matches!(frame.place(callee), Ok(Value::Closure(_))) {
            return self.call_closure_place(frame, callee, args);
        }
        match self.expr(frame, callee, None)? {
            Value::Closure(mut closure) => self.invoke_closure(frame, &mut closure, args),
            _ => Err(runtime("called value is not a closure").into()),
        }
    }

    /// `f(args)` where the local `f` holds a closure (locals shadow functions of that name).
    // @sace-calls call_closure_place
    pub(super) fn call_local_closure(&mut self, frame: &mut Frame, name: &str, args: &[CallArg]) -> Option<Flow> {
        matches!(frame.get(name), Ok(Value::Closure(_)))
            .then(|| self.call_closure_place(frame, &Expr::Var(name.into(), Span::default()), args))
    }

    /// Calls the closure stored at `place`, then stores its updated captured state back there.
    // @sace-calls invoke_closure
    fn call_closure_place(&mut self, frame: &mut Frame, place: &Expr, args: &[CallArg]) -> Flow {
        let Value::Closure(mut closure) = frame.place(place)?.clone() else {
            return Err(runtime("called value is not a closure").into());
        };
        let result = self.invoke_closure(frame, &mut closure, args);
        if let Ok(slot) = frame.place(place) {
            *slot = Value::Closure(closure);
        }
        result
    }

    /// Spends a single-use closure's one call (shared by all its copies), binds the arguments
    /// by parameter mode, runs the body over the captured environment in a fresh frame, keeps
    /// the updated captures, and writes back `edit` arguments, closures passed as arguments,
    /// and the `edit` captures of every closure (this one or one it captured) created here.
    // @sace-calls argument
    // @sace-calls sync_closures
    // @sace-calls refresh
    // @sace-calls alloc_frame_id
    // @sace-calls closure_body
    // @sace-calls return_closures
    fn invoke_closure(&mut self, frame: &mut Frame, closure: &mut Closure, args: &[CallArg]) -> Flow {
        if let Some(once_id) = closure.once_id
            && !self.consumed_once.insert(once_id)
        {
            return Err(runtime("single-use closure called twice").into());
        }
        let code = Arc::clone(&closure.code);
        if args.len() != code.params.len() {
            return Err(runtime("closure called with the wrong number of arguments").into());
        }
        let mut values = Vec::with_capacity(args.len());
        for (arg, param) in args.iter().zip(&code.params) {
            values.push(self.argument(frame, arg, param, &param.ty.substitute(&code.subst))?);
        }
        sync_closures(frame, &mut values);
        refresh(frame, closure);
        let params: Bindings = code.params.iter().map(|param| param.name.clone()).zip(values).collect();
        let mut types = code.types.clone();
        types.extend(code.params.iter().map(|param| (param.name.clone(), param.ty.substitute(&code.subst))));
        let env = std::mem::take(&mut closure.env);
        let id = self.alloc_frame_id();
        let mut inner = Frame { id, scopes: vec![env, params], ret: Some(code.ret.clone()), subst: code.subst.clone(), types, ..Frame::default() };
        let result = self.closure_body(&mut inner, &code);
        let mut scopes = inner.scopes.into_iter();
        closure.env = scopes.next().unwrap_or_default();
        let mut params = scopes.next().unwrap_or_default();
        let mut value = result?;
        return_closures(frame, args, &code.params, &mut params, Some(closure), &mut value);
        for (arg, param) in args.iter().zip(&code.params) {
            if param.mode == ParamMode::Edit {
                *frame.place(&arg.expr)? = params.get(&param.name).cloned().ok_or_else(|| runtime("missing edit parameter"))?;
            }
        }
        Ok(value)
    }

    /// The body under the call-depth and fuel budgets; `return` ends it early.
    // @sace-calls step
    // @sace-calls closure_statements
    // @sace-calls contract_fault
    fn closure_body(&mut self, inner: &mut Frame, code: &ClosureCode) -> Flow {
        self.step()?;
        if self.depth == 64 {
            return Err(SalFault::FuelExhausted.into());
        }
        self.depth += 1;
        let result = self.closure_statements(inner, code);
        self.depth -= 1;
        match result {
            Ok(value) | Err(Exit::Return(value)) => Ok(value),
            Err(exit) => Err(Exit::Fault(exit.contract_fault())),
        }
    }

    /// A value-returning body that falls off its end yields its trailing expression.
    // @sace-calls enter
    // @sace-calls statements
    // @sace-calls leave
    // @sace-calls block
    fn closure_statements(&mut self, inner: &mut Frame, code: &ClosureCode) -> Flow {
        match code.body.split_last() {
            Some((Stmt::Expr { expr, .. }, init)) if code.ret != TypeExpr::unit() => {
                let saved = inner.enter(Bindings::new());
                let result = match self.statements(inner, init, &code.ret) {
                    Ok(Some(value)) => Ok(value),
                    Ok(None) => self.expr(inner, expr, Some(&code.ret)),
                    Err(exit) => Err(exit),
                };
                inner.leave(saved);
                result
            }
            _ => Ok(self.block(inner, &code.body, &code.ret, Bindings::new())?.unwrap_or(Value::Unit)),
        }
    }
}

/// Before closures created in this frame are passed on (directly, inside a container, or
/// captured by another closure), load their `edit` captures from the frame's variables.
// @sace-calls each_closure
// @sace-calls load_edits
pub(super) fn sync_closures(frame: &mut Frame, values: &mut [Value]) {
    each_closure(values.iter_mut(), &mut |closure| load_edits(frame, closure));
}

/// After a call returns: closures passed by value come back with their updated captures,
/// written to the argument place. The `edit` captures changed by the `called` closure itself
/// or by those arguments (or by closures any of them captured) that were created here are
/// written to their variables. Closures in the returned value escape the callee.
// @sace-calls changed_edits
// @sace-calls scope_slot
// @sace-calls escape
pub(super) fn return_closures(
    frame: &mut Frame,
    args: &[CallArg],
    params: &[Param],
    bindings: &mut Bindings,
    called: Option<&mut Closure>,
    value: &mut Value,
) {
    // Every change is collected before any is stored, so the stale copy held by a closure
    // that was passed or captured but never called cannot overwrite a fresh value.
    let mut changes = Vec::new();
    if let Some(closure) = called {
        changed_edits(frame, closure, &mut changes);
    }
    for (arg, param) in args.iter().zip(params).filter(|(_, param)| param.mode == ParamMode::Read) {
        let Some(Value::Closure(closure)) = bindings.get_mut(&param.name) else { continue };
        changed_edits(frame, closure, &mut changes);
        if matches!(arg.expr, Expr::Var(..) | Expr::FieldAccess { .. })
            && let Ok(slot @ Value::Closure(_)) = frame.place(&arg.expr)
        {
            *slot = Value::Closure(closure.clone());
        }
    }
    for (name, changed) in changes {
        if let Some(slot) = scope_slot(frame, &name) {
            *slot = changed;
        }
    }
    escape(value);
}

/// The innermost binding of `name` in `frame`.
fn scope_slot<'f>(frame: &'f mut Frame, name: &str) -> Option<&'f mut Value> {
    frame.scopes.iter_mut().rev().find_map(|scope| scope.get_mut(name))
}

/// Load the `edit` captures of `closure`, and of every closure it captures, created in `frame`.
// @sace-calls load_edits
// @sace-calls each_closure
fn refresh(frame: &mut Frame, closure: &mut Closure) {
    load_edits(frame, closure);
    each_closure(closure.env.values_mut(), &mut |closure| load_edits(frame, closure));
}

/// Load a closure's `edit` captures from `frame`, if `frame` created it.
// @sace-calls scope_slot
fn load_edits(frame: &mut Frame, closure: &mut Closure) {
    if closure.origin != Some(frame.id) {
        return;
    }
    for name in &closure.edits {
        if let Some(value) = scope_slot(frame, name) {
            closure.env.insert(name.clone(), value.clone());
        }
    }
}

/// Collect the `edit` captures that `closure`, or a closure it captures, created in `frame`
/// changed during a call. `refresh` / `sync_closures` loaded every such copy from `frame`
/// before the call and the callee cannot reach `frame`, so a copy that differs from its
/// variable was changed by the call; an unchanged copy is skipped.
// @sace-calls scope_slot
// @sace-calls each_closure
fn changed_edits(frame: &mut Frame, closure: &mut Closure, changes: &mut Vec<(String, Value)>) {
    let mut collect = |closure: &mut Closure| {
        if closure.origin != Some(frame.id) {
            return;
        }
        for name in &closure.edits {
            if let (Some(slot), Some(value)) = (scope_slot(frame, name), closure.env.get(name))
                && slot != value
            {
                changes.push((name.clone(), value.clone()));
            }
        }
    };
    collect(closure);
    each_closure(closure.env.values_mut(), &mut collect);
}

/// Closures leaving their creating function keep their `edit` captures as private state,
/// wherever they sit in the returned value.
// @sace-calls each_closure
fn escape(value: &mut Value) {
    each_closure([value], &mut |closure| closure.origin = None);
}

/// Visits every closure reachable from `roots` through every container and wrapper (arrays,
/// records, choices, maps, `Own`, `Secret`) and through captured environments, outer before
/// inner. The worklist is explicit so long `Own` chains cannot overflow the host stack.
// @sace-calls get_mut
fn each_closure<'v>(roots: impl IntoIterator<Item = &'v mut Value>, visit: &mut impl FnMut(&mut Closure)) {
    let mut pending: Vec<&'v mut Value> = roots.into_iter().collect();
    while let Some(value) = pending.pop() {
        match value {
            Value::Closure(closure) => {
                visit(closure);
                pending.extend(closure.env.values_mut());
            }
            Value::List(items) | Value::Choice(_, _, items) => pending.extend(items.iter_mut()),
            Value::Map(fields) | Value::Record(_, fields) => pending.extend(fields.values_mut()),
            Value::Own(own) => pending.extend(own.get_mut()),
            Value::Secret(inner) => pending.push(inner),
            Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Int8(_)
            | Value::Int16(_)
            | Value::Int32(_)
            | Value::UInt8(_)
            | Value::UInt16(_)
            | Value::UInt32(_)
            | Value::UInt64(_)
            | Value::Int128(_)
            | Value::UInt128(_)
            | Value::Float32(_)
            | Value::Float64(_)
            | Value::Decimal(..)
            | Value::String(_)
            | Value::BytesHandle(_)
            | Value::PoolHandle { .. }
            | Value::StrSlice(_) => {}
        }
    }
}
