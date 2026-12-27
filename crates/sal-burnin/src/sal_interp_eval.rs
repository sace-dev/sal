#[path = "sal_interp_expr.rs"]
mod expr;

#[path = "sal_interp_specs.rs"]
mod specs;

use super::heap::Heap;
use super::ops::{make_int, type_name, type_of};
use super::{Eval, EvalOutcome, EvalValue, SalFault, Value, runtime};
use sal_core::{ContractClause, Expr, FnDecl, Item, Module, Pattern, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

type Bindings = BTreeMap<String, Value>;
type Types = BTreeMap<String, TypeExpr>;
type Flow<T = Value> = Result<T, Exit>;

enum Exit {
    Fault(SalFault),
    Return(Value),
    Break,
    Continue,
}

impl From<SalFault> for Exit {
    fn from(fault: SalFault) -> Self {
        Self::Fault(fault)
    }
}

impl Exit {
    fn contract_fault(self) -> SalFault {
        match self {
            Self::Fault(fault) => fault,
            Self::Return(_) => runtime("unexpected early return in contract"),
            Self::Break | Self::Continue => runtime("loop exit outside a loop"),
        }
    }
}

#[derive(Default)]
struct Frame {
    /// Unique activation id from `Interpreter::alloc_frame_id` (never reused).
    id: u64,
    scopes: Vec<Bindings>,
    old: Bindings,
    /// `old(...)` values (or entry faults) captured at function entry.
    old_snapshots: BTreeMap<usize, Eval<Value>>,
    /// Return type of the running function, for `return` inside branch expressions.
    ret: Option<TypeExpr>,
    /// Type-parameter bindings of the running generic instantiation.
    subst: Types,
    /// Declared (instantiated) types of parameters and annotated `let`s in scope.
    types: Types,
}

impl Frame {
    fn get(&self, name: &str) -> Eval<&Value> {
        self.scopes
            .iter()
            .rev()
            .find_map(|scope| scope.get(name))
            .ok_or_else(|| runtime(format!("unbound variable {name}")))
    }
    fn bind(&mut self, name: String, value: Value) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, value);
        }
    }
    /// Opens a scope; its bindings hide outer static types until `leave` restores them.
    fn enter(&mut self, bindings: Bindings) -> Types {
        let saved = self.types.clone();
        bindings.keys().for_each(|name| drop(self.types.remove(name)));
        self.scopes.push(bindings);
        saved
    }
    fn leave(&mut self, saved: Types) {
        self.scopes.pop();
        self.types = saved;
    }
    fn place(&mut self, target: &Expr) -> Eval<&mut Value> {
        match target {
            Expr::Var(name, _) => self
                .scopes
                .iter_mut()
                .rev()
                .find_map(|scope| scope.get_mut(name))
                .ok_or_else(|| runtime(format!("unbound place {name}"))),
            Expr::FieldAccess { base, field, .. } => match self.place(base)? {
                Value::Record(_, fields) => fields
                    .get_mut(field)
                    .ok_or_else(|| runtime(format!("unknown field {field}"))),
                _ => Err(runtime("field place requires a record")),
            },
            _ => Err(runtime("expected writable place")),
        }
    }
}

pub(super) struct Interpreter<'a> {
    module: &'a Module,
    fuel: u64,
    depth: usize,
    heap: Heap,
    /// Last id handed out to a frame activation or single-use closure (monotonic).
    next_frame_id: u64,
    /// Single-use closure ids already called.
    consumed_once: BTreeSet<u64>,
}

impl<'a> Interpreter<'a> {
    // @sace-calls invoke
    // @sace-calls new
    pub(super) fn run(
        module: &'a Module,
        entry_fn: &str,
        args: &[EvalValue],
        fuel: u64,
    ) -> Result<EvalOutcome, String> {
        let Some(Item::Fn(entry)) = module
            .items
            .iter()
            .find(|item| matches!(item, Item::Fn(f) if f.sig.name == entry_fn))
        else {
            return Err(format!("missing entry function {entry_fn}"));
        };
        if entry.sig.params.len() != args.len() {
            return Err(format!("incorrect arity for entry function {entry_fn}"));
        }
        let mut interpreter = Self { module, fuel, depth: 0, heap: Heap::new(module), next_frame_id: 0, consumed_once: BTreeSet::new() };
        // @sace-calls value_from_host
        // @sace-calls value_to_host
        let args = args
            .iter()
            .cloned()
            .zip(&entry.sig.params)
            .map(|(value, param)| {
                let value = interpreter.heap.value_from_host(value);
                if matches!(&param.ty, TypeExpr::Generic { name, .. } if name == "Secret")
                    && !matches!(value, Value::Secret(_))
                {
                    Value::Secret(Box::new(value))
                } else {
                    value
                }
            })
            .collect();
        Ok(match interpreter.invoke(entry, args, Types::new()) {
            Ok((value, _)) => EvalOutcome::Value(interpreter.heap.value_to_host(value)),
            Err(fault) => EvalOutcome::Fault(fault),
        })
    }

    fn step(&mut self) -> Eval<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or(SalFault::FuelExhausted)?;
        Ok(())
    }
    fn invoke(&mut self, function: &FnDecl, args: Vec<Value>, subst: Types) -> Eval<(Value, Bindings)> {
        // @sace-calls function_body
        self.step()?;
        // Bound the host stack as well as the total work.
        if self.depth == 64 {
            return Err(SalFault::FuelExhausted);
        }
        self.depth += 1;
        let result = self.function_body(function, args, subst);
        self.depth -= 1;
        result
    }
    fn function_body(&mut self, f: &FnDecl, args: Vec<Value>, subst: Types) -> Eval<(Value, Bindings)> {
        let params: Bindings = f
            .sig
            .params
            .iter()
            .map(|param| param.name.clone())
            .zip(args)
            .collect();
        let types = f.sig.params.iter().map(|p| (p.name.clone(), p.ty.substitute(&subst))).collect();
        let ret = f.sig.ret.substitute(&subst);
        let mut frame =
            Frame { id: self.alloc_frame_id(), old: params.clone(), scopes: vec![params], old_snapshots: BTreeMap::new(), ret: Some(ret.clone()), subst, types };
        for clause in &f.contracts {
            if let ContractClause::Requires(expr, _) = clause
                && !boolean(
                    self.expr(&mut frame, expr, None)
                        .map_err(|exit| exit.contract_fault())?,
                )?
            {
                return Err(SalFault::Contract);
            }
        }
        let mut old_stack: Vec<&Expr> = Vec::new();
        for clause in &f.contracts {
            if let ContractClause::Ensures(root, _) = clause {
                old_stack.push(root);
                while let Some(node) = old_stack.pop() {
                    match node {
                        Expr::Old { expr: inner, .. } => {
                            let key = std::ptr::from_ref(node).addr();
                            // A fault (e.g. inside an untaken `ensures` branch) is kept,
                            // not raised: it only matters if that `old(...)` is evaluated.
                            let snap = self.expr(&mut frame, inner, None).map_err(|exit| exit.contract_fault());
                            frame.old_snapshots.insert(key, snap);
                        }
                        Expr::UnitWrap { expr: inner, .. }
                        | Expr::Cast { expr: inner, .. }
                        | Expr::Unary { expr: inner, .. }
                        | Expr::FieldAccess { base: inner, .. }
                        | Expr::Try { expr: inner, .. } => old_stack.push(inner),
                        Expr::Binary { lhs, rhs, .. } => {
                            old_stack.push(rhs);
                            old_stack.push(lhs);
                        }
                        Expr::Call { args, .. } => {
                            for arg in args.iter().rev() {
                                old_stack.push(&arg.expr);
                            }
                        }
                        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
                            for arg in args.iter().rev() {
                                old_stack.push(&arg.expr);
                            }
                            old_stack.push(receiver);
                        }
                        Expr::IntLit(..)
                        | Expr::FloatLit(..)
                        | Expr::BoolLit(..)
                        | Expr::StrLit(..)
                        | Expr::Var(..)
                        | Expr::Closure { .. }
                        | Expr::Unsafe { .. } => {}
                        // Contract branches are single value expressions.
                        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                            old_stack.push(cond);
                            old_stack.extend(then_body.iter().chain(else_body).filter_map(stmt_value));
                        }
                        Expr::Match { scrutinee, arms, .. } => {
                            old_stack.push(scrutinee);
                            old_stack.extend(arms.iter().flat_map(|arm| &arm.body).filter_map(stmt_value));
                        }
                        Expr::ArrayLit { elements, .. } => old_stack.extend(elements.iter().rev()),
                    }
                }
            }
        }
        // @sace-calls expr
        // @sace-calls contract_fault
        // @sace-calls block
        // @sace-calls stmt_value
        // @sace-calls alloc_frame_id
        let value = match self.block(&mut frame, &f.body, &ret, Bindings::new()) {
            Ok(value) => value.unwrap_or(Value::Unit),
            Err(Exit::Return(value)) => value,
            Err(exit) => return Err(exit.contract_fault()),
        };
        frame.scopes.push(Bindings::from([("result".into(), value.clone())]));
        for clause in &f.contracts {
            if let ContractClause::Ensures(expr, _) = clause
                && !boolean(
                    self.expr(&mut frame, expr, None)
                        .map_err(|exit| exit.contract_fault())?,
                )?
            {
                return Err(SalFault::Contract);
            }
        }
        Ok((value, frame.scopes.into_iter().next().unwrap_or_default()))
    }
    fn block(
        &mut self,
        frame: &mut Frame,
        body: &[Stmt],
        ret: &TypeExpr,
        bindings: Bindings,
    ) -> Flow<Option<Value>> {
        // @sace-calls statements
        // @sace-calls enter
        // @sace-calls leave
        let saved = frame.enter(bindings);
        let result = self.statements(frame, body, ret);
        frame.leave(saved);
        result
    }
    fn exec_stmt(&mut self, frame: &mut Frame, stmt: &Stmt, ret: &TypeExpr) -> Flow<Option<Value>> {
        // @sace-calls bind, place, for_range, loop_pass, block, expr, check_loop_head
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let ty = ty.as_ref().map(|ty| ty.substitute(&frame.subst));
                let value = self.expr(frame, value, ty.as_ref())?;
                match ty { Some(t) => frame.types.insert(name.clone(), t), None => frame.types.remove(name) };
                frame.bind(name.clone(), value);
                Ok(None)
            }
            Stmt::Assign { target, value, .. } => {
                let ty = type_of(frame.place(target)?);
                let value = self.expr(frame, value, ty.as_ref())?;
                *frame.place(target)? = value;
                Ok(None)
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                let b = if boolean(self.expr(frame, cond, None)?)? { then_body } else { else_body };
                self.block(frame, b, ret, Bindings::new())
            }
            Stmt::IfLet { pattern: pat, scrutinee, then_body, else_body, .. } => {
                let v = self.expr(frame, scrutinee, None)?;
                if let Some(b) = pattern(pat, &v) { self.block(frame, then_body, ret, b) } else { self.block(frame, else_body, ret, Bindings::new()) }
            }
            Stmt::While { cond, body, .. } => {
                let mut prev = None;
                while let Some(body) = self.check_loop_head(frame, cond, body, &mut prev)? {
                    match loop_pass(self.block(frame, body, ret, Bindings::new()))? {
                        Pass::Next => {}
                        Pass::Stop => break,
                        Pass::Return(value) => return Ok(Some(value)),
                    }
                }
                Ok(None)
            }
            Stmt::ForRange { var, start, end, body, .. } => self.for_range(frame, var, (start, end), body, ret),
            Stmt::ForEach { var, iter, body, .. } => {
                let items = match self.expr(frame, iter, None)? {
                    Value::List(items) => items,
                    Value::Int(handle) => self.heap.list_items(handle)?,
                    _ => return Err(runtime("for ... in expects Array, List, or Slice").into()),
                };
                for item in items {
                    self.step()?;
                    match loop_pass(self.block(frame, body, ret, Bindings::from([(var.clone(), item)])))? {
                        Pass::Next => {}
                        Pass::Stop => return Ok(None),
                        Pass::Return(value) => return Ok(Some(value)),
                    }
                }
                Ok(None)
            }
            Stmt::Break(_) => Err(Exit::Break),
            Stmt::Continue(_) => Err(Exit::Continue),
            Stmt::Match { scrutinee, arms, .. } => {
                let value = self.expr(frame, scrutinee, None)?;
                let (arm, bindings) = arms.iter().find_map(|a| pattern(&a.pattern, &value).map(|b| (a, b)))
                    .ok_or_else(|| runtime("nonexhaustive match"))?;
                self.block(frame, &arm.body, ret, bindings)
            }
            Stmt::Return { value, .. } => Ok(Some(match value { Some(e) => self.expr(frame, e, Some(ret))?, None => Value::Unit })),
            Stmt::Expr { expr, .. } => { self.expr(frame, expr, None)?; Ok(None) }
            Stmt::Defer { .. } => Ok(None),
            Stmt::Unsafe { body, .. } => self.block(frame, body, ret, Bindings::new()),
            Stmt::Fiber(fiber) => Err(runtime(format!("`{}` needs the fiber runtime", fiber.kind.word())).into()),
        }
    }
    fn unwind_defers(&mut self, frame: &mut Frame, defers: &[&[Stmt]], ret: &TypeExpr) -> Flow<()> {
        // @sace-calls block
        for d in defers.iter().rev() { self.block(frame, d, ret, Bindings::new())?; }
        Ok(())
    }
    fn statements(&mut self, frame: &mut Frame, body: &[Stmt], ret: &TypeExpr) -> Flow<Option<Value>> {
        // @sace-calls step, block, exec_stmt, unwind_defers
        let mut defers: Vec<&[Stmt]> = Vec::new();
        let res = (|| -> Flow<Option<Value>> {
            for (i, stmt) in body.iter().enumerate() {
                self.step()?;
                if let Stmt::Defer { body, .. } = stmt { defers.push(body); continue; }
                if let Stmt::Let { name, .. } = stmt && !defers.is_empty() && frame.scopes.iter().any(|s| s.contains_key(name)) {
                    return self.block(frame, &body[i..], ret, Bindings::new());
                }
                if let Some(v) = self.exec_stmt(frame, stmt, ret)? { return Ok(Some(v)); }
            }
            Ok(None)
        })();
        if !matches!(res, Err(Exit::Fault(_))) { self.unwind_defers(frame, &defers, ret)?; }
        res
    }

    // @sace-calls loop_pass
    // @sace-calls block
    fn for_range(
        &mut self,
        frame: &mut Frame,
        var: &str,
        bounds: (&Expr, &Expr),
        body: &[Stmt],
        ret: &TypeExpr,
    ) -> Flow<Option<Value>> {
        // @sace-calls range_limits
        let (ty, mut index, stop) = self.range_limits(frame, bounds)?;
        while index < stop {
            self.step()?;
            let value = make_int(index, type_name(&ty)).ok_or(SalFault::Overflow)?;
            let scope = Bindings::from([(var.to_string(), value)]);
            match loop_pass(self.block(frame, body, ret, scope))? {
                Pass::Next => {}
                Pass::Stop => return Ok(None),
                Pass::Return(value) => return Ok(Some(value)),
            }
            index += 1;
        }
        let count = body.iter().take_while(|stmt| matches!(stmt,
            Stmt::Expr { expr: Expr::Call { callee, .. }, .. } if callee == "$spec.invariant"
        )).count();
        if count > 0 {
            let value = make_int(index, type_name(&ty)).ok_or(SalFault::Overflow)?;
            self.block(frame, &body[..count], ret, Bindings::from([(var.to_string(), value)]))?;
        }
        Ok(None)
    }
}

/// Outcome of one loop-body pass.
enum Pass {
    Next,
    Stop,
    Return(Value),
}

/// `continue` (or falling off the body) runs the next pass; `break` stops the loop.
fn loop_pass(result: Flow<Option<Value>>) -> Flow<Pass> {
    match result {
        Ok(None) | Err(Exit::Continue) => Ok(Pass::Next),
        Err(Exit::Break) => Ok(Pass::Stop),
        Ok(Some(value)) => Ok(Pass::Return(value)),
        Err(exit) => Err(exit),
    }
}

/// The value expression of an expression-statement.
fn stmt_value(stmt: &Stmt) -> Option<&Expr> {
    match stmt {
        Stmt::Expr { expr, .. } => Some(expr),
        _ => None,
    }
}

fn boolean(value: Value) -> Eval<bool> {
    match value { Value::Bool(b) => Ok(b), _ => Err(runtime("expected Bool")) }
}

fn pattern(pat: &Pattern, value: &Value) -> Option<Bindings> {
    match (pat, value) {
        (Pattern::Wildcard, _) => Some(Bindings::new()),
        (Pattern::Int(n), v) if v.integer() == Some(*n) => Some(Bindings::new()),
        (Pattern::Bool(a), Value::Bool(b)) if a == b => Some(Bindings::new()),
        (Pattern::UInt128(n), Value::UInt128(v)) if n == v => Some(Bindings::new()),
        (Pattern::Binding(name), v) => {
            let mut b = Bindings::new();
            if name != "_" { b.insert(name.clone(), v.clone()); }
            Some(b)
        }
        (Pattern::Str(s), Value::String(v)) if s == v => Some(Bindings::new()),
        (Pattern::Range { start, end, inclusive }, v) if v.integer().is_some_and(|n| n >= *start && if *inclusive { n <= *end } else { n < *end }) => Some(Bindings::new()),
        (Pattern::Or(alts), v) => alts.iter().find_map(|alt| pattern(alt, v)),
        (Pattern::Variant { name, patterns }, Value::Choice(owner, variant, values)) if sal_core::ast::matches_variant(owner, variant, name) && patterns.len() == values.len() => {
            let mut out = Bindings::new();
            for (sub, val) in patterns.iter().zip(values) {
                out.extend(pattern(sub, val)?);
            }
            Some(out)
        }
        _ => None,
    }
}
