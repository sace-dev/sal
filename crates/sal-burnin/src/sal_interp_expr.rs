#[path = "sal_interp_call.rs"]
mod call;

#[path = "sal_interp_closures.rs"]
mod closures;

#[path = "sal_interp_poly.rs"]
mod poly;

#[path = "sal_interp_struct.rs"]
mod structural;

use super::{Bindings, Exit, Flow, Frame, Interpreter, boolean, pattern};
use crate::sal_interp::ops::{
    bit_not, bitwise, cast, decimal_builtin, float_literal, int_literal, make_int, negate,
    numeric, pop_count, rotate, type_name, type_of,
};
use crate::sal_interp::{SalFault, Value, runtime};
use sal_core::ast::CallArg;
use sal_core::{BinOp, Expr, Item, MatchArm, Stmt, TypeExpr, UnaryOp};

impl<'a> Interpreter<'a> {
    pub(super) fn expr(&mut self, frame: &mut Frame, expr: &Expr, hint: Option<&TypeExpr>) -> Flow {
        // @sace-calls step
        // @sace-calls unit_base
        // @sace-calls cast
        // @sace-calls float_literal
        // @sace-calls int_literal
        // @sace-calls make_int
        // @sace-calls negate
        // @sace-calls base_type
        // @sace-calls binary
        // @sace-calls call, method_call
        // @sace-calls bit_not
        // @sace-calls branch_value
        // @sace-calls match_value
        // @sace-calls closure_expr
        // @sace-calls alloc_frame_id
        self.step()?;
        Ok(match expr {
            Expr::IntLit(n, _) => int_literal(*n, hint),
            Expr::FloatLit(n, raw, _) => float_literal(*n, raw, hint),
            Expr::BoolLit(v, _) => Ok(Value::Bool(*v)),
            Expr::StrLit(v, _) => Ok(Value::String(v.clone())),
            Expr::Var(name, _) => match frame.get(name) {
                Ok(value) => Ok(value.clone()),
                Err(_) if name == "Unit" => Ok(Value::Unit),
                Err(_) => return self.call(frame, name, &[], &[], hint),
            },
            Expr::UnitWrap { expr, unit, .. } => {
                let base = self.unit_base(unit);
                return self.expr(frame, expr, base);
            }
            Expr::Cast { expr, ty, .. } => {
                let target = self.base_type(ty).clone();
                let hint = match expr.as_ref() {
                    Expr::FloatLit(..) if matches!(type_name(&target), "Decimal" | "Float32") => {
                        Some(&target)
                    }
                    Expr::Unary {
                        op: UnaryOp::Neg,
                        expr,
                        ..
                    } if matches!(type_name(&target), "Decimal" | "Float32")
                        && matches!(expr.as_ref(), Expr::FloatLit(..)) =>
                    {
                        Some(&target)
                    }
                    _ => None,
                };
                if let Some(n) = expr.integer_literal()
                    && sal_core::IntWidth::from_type_name(type_name(&target)).is_some()
                {
                    return Ok(make_int(n, type_name(&target)).ok_or(SalFault::CastOverflow)?);
                }
                cast(self.expr(frame, expr, hint)?, &target)
            }
            Expr::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => {
                if let Expr::IntLit(n, _) = expr.as_ref() {
                    self.step()?;
                    return Ok(int_literal(
                        n.checked_neg().ok_or(SalFault::Overflow)?,
                        hint,
                    )?);
                }
                negate(self.expr(frame, expr, hint)?)
            }
            Expr::Unary {
                op: UnaryOp::Not,
                expr,
                ..
            } => Ok(Value::Bool(!boolean(self.expr(frame, expr, None)?)?)),
            Expr::Unary {
                op: UnaryOp::BitNot,
                expr,
                ..
            } => bit_not(self.expr(frame, expr, hint)?),
            Expr::Binary { op, lhs, rhs, .. } => return self.binary(frame, *op, lhs, rhs, hint),
            Expr::FieldAccess { base, field, .. } => match self.expr(frame, base, None)? {
                Value::Record(_, mut fields) => fields
                    .remove(field)
                    .ok_or_else(|| runtime(format!("unknown field {field}"))),
                _ => Err(runtime("field access requires a record")),
            },
            Expr::Call { callee, args, type_args, .. } => {
                return self.call(frame, callee, args, type_args, hint);
            }
            Expr::Old { expr: inner, .. } => {
                let key = std::ptr::from_ref(expr).addr();
                // A snapshot that faulted at entry only faults once its branch is reached.
                if let Some(val) = frame.old_snapshots.get(&key) {
                    return val.clone().map_err(Exit::from);
                }
                let id = self.alloc_frame_id();
                return self.expr(&mut Frame { id, scopes: vec![frame.old.clone()], subst: frame.subst.clone(), ..Frame::default() }, inner, hint);
            }
            Expr::Try { expr, .. } => return try_value(self.expr(frame, expr, None)?),
            Expr::Unsafe { body, .. } => return self.branch_value(frame, body, Bindings::new(), hint),
            Expr::If { cond, then_body, else_body, .. } => {
                let branch = if boolean(self.expr(frame, cond, None)?)? { then_body } else { else_body };
                let width = sibling_width(frame, [then_body, else_body].into_iter().map(Vec::as_slice));
                return self.branch_value(frame, branch, Bindings::new(), hint.or(width.as_ref()));
            }
            Expr::IfLet { pattern: pat, scrutinee, then_body, else_body, .. } => {
                let v = self.expr(frame, scrutinee, None)?;
                let width = sibling_width(frame, [then_body, else_body].into_iter().map(Vec::as_slice));
                let (branch, binds) = match pattern(pat, &v) { Some(b) => (then_body, b), None => (else_body, Bindings::new()) };
                return self.branch_value(frame, branch, binds, hint.or(width.as_ref()));
            }
            Expr::Match { scrutinee, arms, .. } => return self.match_value(frame, scrutinee, arms, hint),
            // @sace-calls array_lit
            Expr::ArrayLit { elements, repeat, .. } => return self.array_lit(frame, elements, *repeat, hint),
            Expr::MethodCall { receiver, method, args, .. } => return self.method_call(frame, receiver, method, args, hint),
            Expr::Closure { .. } | Expr::CallExpr { .. } => return self.closure_expr(frame, expr, hint),
        }?)
    }
    /// Without an expected array type, element 0 types the rest (as in the checker).
    /// `[value; count]` evaluates its one value once and copies it `count` times.
    fn array_lit(&mut self, frame: &mut Frame, elements: &[Expr], repeat: Option<usize>, hint: Option<&TypeExpr>) -> Flow {
        let mut elem = match hint {
            Some(TypeExpr::Array { elem, .. }) => Some(elem.as_ref().clone()),
            _ => None,
        };
        let mut values = Vec::with_capacity(elements.len());
        for element in elements {
            let value = self.expr(frame, element, elem.as_ref())?;
            if elem.is_none() {
                elem = type_of(&value);
            }
            values.push(value);
        }
        if let (Some(count), [value]) = (repeat, values.as_slice()) {
            return Ok(Value::List(vec![value.clone(); count]));
        }
        Ok(Value::List(values))
    }
    fn match_value(
        &mut self,
        frame: &mut Frame,
        scrutinee: &Expr,
        arms: &[MatchArm],
        hint: Option<&TypeExpr>,
    ) -> Flow {
        let value = self.expr(frame, scrutinee, None)?;
        let (arm, bindings) = arms
            .iter()
            .find_map(|arm| pattern(&arm.pattern, &value).map(|bindings| (arm, bindings)))
            .ok_or_else(|| runtime("nonexhaustive match"))?;
        // @sace-calls sibling_width
        let width = sibling_width(frame, arms.iter().map(|a| a.body.as_slice()));
        self.branch_value(frame, &arm.body, bindings, hint.or(width.as_ref()))
    }
    /// Runs one branch of an `if`/`match` expression in its own scope; a `return`
    /// inside it unwinds through the enclosing expression as `Exit::Return`.
    fn branch_value(
        &mut self,
        frame: &mut Frame,
        body: &[Stmt],
        bindings: Bindings,
        hint: Option<&TypeExpr>,
    ) -> Flow {
        let ret = frame.ret.clone().unwrap_or_else(TypeExpr::unit);
        let (tail, init) = body.split_last().ok_or_else(|| runtime("empty branch"))?;
        // @sace-calls enter
        // @sace-calls leave
        // @sace-calls step
        // @sace-calls exec_stmt
        // @sace-calls unwind_defers
        // @sace-calls statements
        let saved = frame.enter(bindings);
        let mut defers: Vec<&[Stmt]> = Vec::new();
        let mut res = (|| -> Flow {
            for (i, stmt) in init.iter().enumerate() {
                self.step()?;
                if let Stmt::Defer { body, .. } = stmt { defers.push(body); continue; }
                if let Stmt::Let { name, .. } = stmt && !defers.is_empty() && frame.scopes.iter().any(|s| s.contains_key(name)) {
                    return self.branch_value(frame, &body[i..], Bindings::new(), hint);
                }
                if let Some(value) = self.exec_stmt(frame, stmt, &ret)? { return Err(Exit::Return(value)); }
            }
            match tail {
                Stmt::Expr { expr, .. } => self.expr(frame, expr, hint),
                Stmt::Return { value, .. } => {
                    self.step()?;
                    let v = match value { Some(e) => self.expr(frame, e, Some(&ret))?, None => super::Value::Unit };
                    Err(Exit::Return(v))
                }
                _ => match self.statements(frame, std::slice::from_ref(tail), &ret) {
                    Ok(Some(value)) => Err(Exit::Return(value)),
                    Ok(None) => Err(runtime("branch produced no value").into()),
                    Err(exit) => Err(exit),
                },
            }
        })();
        if !matches!(res, Err(Exit::Fault(_))) && let Err(e) = self.unwind_defers(frame, &defers, &ret) { res = Err(e); }
        frame.leave(saved);
        res
    }
    fn unit_base(&self, name: &str) -> Option<&'a TypeExpr> {
        self.module.items.iter().find_map(|item| match item {
            Item::Unit(unit) if unit.name == name => Some(&unit.base),
            Item::TypeAlias(alias) if alias.name == name => Some(&alias.base),
            _ => None,
        })
    }
    fn base_type<'t>(&'t self, ty: &'t TypeExpr) -> &'t TypeExpr {
        self.unit_base(type_name(ty)).unwrap_or(ty)
    }
    fn binary(
        &mut self,
        frame: &mut Frame,
        op: BinOp,
        lhs: &Expr,
        rhs: &Expr,
        hint: Option<&TypeExpr>,
    ) -> Flow {
        // @sace-calls numeric
        // @sace-calls type_of
        // @sace-calls bitwise
        if matches!(op, BinOp::And | BinOp::Or) {
            let left = boolean(self.expr(frame, lhs, None)?)?;
            if left == (op == BinOp::Or) {
                return Ok(Value::Bool(left));
            }
            return self.expr(frame, rhs, None);
        }
        let hint = hint.filter(|_| {
            op.is_bitwise()
                || matches!(
                    op,
                    BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
                )
        });
        // @sace-calls takes_sibling_type
        let (left, right) =
            if hint.is_none() && takes_sibling_type(lhs) && !takes_sibling_type(rhs) {
                let right = self.expr(frame, rhs, None)?;
                (self.expr(frame, lhs, type_of(&right).as_ref())?, right)
            } else {
                let left = self.expr(frame, lhs, hint)?;
                let right = self.expr(frame, rhs, type_of(&left).as_ref())?;
                (left, right)
            };
        // @sace-calls values_equal
        if matches!(op, BinOp::Eq | BinOp::Ne) && (left.integer().is_none() || right.integer().is_none()) {
            return Ok(Value::Bool(self.heap.values_equal(&left, &right) == (op == BinOp::Eq)));
        }
        // @sace-calls structural_order
        if let Some(value) = self.structural_order(op, &left, &right)? {
            return Ok(value);
        }
        if op.is_bitwise() {
            return Ok(bitwise(op, &left, &right)?);
        }
        Ok(numeric(op, &left, &right)?)
    }
    /// `assertEq(lhs, rhs)`: operands share one type (an untyped literal takes its sibling's)
    /// and compare structurally like `==` (`1.0 == 1.00`, `Bytes` by content).
    // @sace-calls takes_sibling_type
    // @sace-calls values_equal
    fn assert_eq(&mut self, frame: &mut Frame, lhs: &Expr, rhs: &Expr) -> Flow {
        let (left, right) = if takes_sibling_type(lhs) && !takes_sibling_type(rhs) {
            let right = self.expr(frame, rhs, None)?;
            (self.expr(frame, lhs, type_of(&right).as_ref())?, right)
        } else {
            let left = self.expr(frame, lhs, None)?;
            let right = self.expr(frame, rhs, type_of(&left).as_ref())?;
            (left, right)
        };
        if self.heap.values_equal(&left, &right) {
            Ok(Value::Unit)
        } else {
            let (left, right) = (self.heap.value_to_host(left), self.heap.value_to_host(right));
            Err(runtime(format!("assertion failed: {left:?} != {right:?}")).into())
        }
    }

    /// `arraySet(edit array, index, value)`: evaluates index then value, traps when out of bounds.
    // @sace-calls array_slot
    // @sace-calls array_target
    fn array_set(&mut self, frame: &mut Frame, args: &[CallArg]) -> Flow {
        let [array, index, value] = args else {
            return Err(runtime("arraySet expects 3 arguments").into());
        };
        use sal_core::ast::ArrayProjection;
        let (base, path) = array.expr.array_place();
        let mut steps = Vec::new();
        for step in path {
            match step {
                ArrayProjection::Field(field) => steps.push(ArrayStep::Field(field)),
                ArrayProjection::Index(arg) => {
                    let slot = array_slot(&self.expr(frame, &arg.expr, None)?).ok_or(SalFault::Bounds)?;
                    steps.push(ArrayStep::Index(slot));
                    // Validate now, not after evaluating the next operand.
                    array_target(frame, base, &steps)?;
                }
            }
        }
        let slot = array_slot(&self.expr(frame, &index.expr, None)?);
        let hint = match (array_target(frame, base, &steps)?, slot) {
            (Value::List(values), Some(i)) => values.get(i).and_then(type_of),
            _ => None,
        };
        let value = self.expr(frame, &value.expr, hint.as_ref())?;
        let Value::List(values) = array_target(frame, base, &steps)? else {
            return Err(runtime("arraySet requires an array").into());
        };
        *slot.and_then(|i| values.get_mut(i)).ok_or(SalFault::Bounds)? = value;
        Ok(Value::Unit)
    }

    fn builtin(&mut self, name: &str, args: &[Value]) -> Flow {
        // @sace-calls decimal_builtin
        // @sace-calls heap_call
        // @sace-calls rotate
        // @sace-calls pop_count
        // @sace-calls array_slot
        let abi_args;
        let args = if name.starts_with("pool")
            || args
                .iter()
                .all(|arg| !matches!(arg, Value::PoolHandle { .. }))
        {
            args
        } else {
            abi_args = args
                .iter()
                .map(|arg| match arg {
                    Value::PoolHandle { .. } => Value::Int(arg.as_i64().unwrap_or(-1)),
                    value => value.clone(),
                })
                .collect::<Vec<_>>();
            &abi_args
        };
        Ok(match (name, args) {
            ("arrayLength", [Value::List(values)]) => {
                Ok(Value::Int(i64::try_from(values.len()).unwrap_or(i64::MAX)))
            }
            ("rotateLeft", [value, count]) => rotate(true, value, count),
            ("assert", [Value::Bool(holds)]) => {
                if *holds { Ok(Value::Unit) } else { Err(runtime("assertion failed")) }
            }
            ("rotateRight", [value, count]) => rotate(false, value, count),
            ("popCount" | "leadingZeros" | "trailingZeros", [value]) => pop_count(name, value),
            ("wrappingAdd" | "wrappingSub" | "wrappingMul", [lhs, rhs]) => crate::sal_interp::ops::wrapping_arith(name, lhs, rhs),
            ("arrayGet", [Value::List(values), index]) => array_slot(index)
                .and_then(|i| values.get(i))
                .cloned()
                .ok_or(SalFault::Bounds),
            (name, _) if name.starts_with("decimal") => decimal_builtin(name, args),
            _ => self.heap.heap_call(name, args),
        }?)
    }
}

/// Operands typed by their sibling, as in the checker: untyped numeric literals and
/// array literals made only of them.
fn takes_sibling_type(expr: &Expr) -> bool {
    match expr {
        Expr::ArrayLit { elements, .. } => !elements.is_empty() && elements.iter().all(takes_sibling_type),
        _ => expr.is_untyped_numeric(),
    }
}

fn try_value(value: Value) -> Flow {
    match value {
        Value::Choice(ref name, ref variant, ref payload) => {
            match (name.as_str(), variant.as_str(), payload.as_slice()) {
                ("Result", "Ok", [inner]) | ("Option", "Some", [inner]) => Ok(inner.clone()),
                ("Result", "Err", [_]) | ("Option", "None", []) => Err(Exit::Return(value)),
                _ => Err(runtime("expected a valid Result or Option").into()),
            }
        }
        _ => Err(runtime("expected Result or Option").into()),
    }
}

/// Element position for any integer index value; negative or huge indices have none.
fn array_slot(index: &Value) -> Option<usize> {
    usize::try_from(index.integer()?).ok()
}

enum ArrayStep<'a> {
    Field(&'a str),
    Index(usize),
}

fn array_target<'a>(frame: &'a mut Frame, base: &Expr, steps: &[ArrayStep<'_>]) -> Flow<&'a mut Value> {
    let mut place = frame.place(base)?;
    for step in steps {
        place = match (step, place) {
            (ArrayStep::Index(i), Value::List(xs)) => xs.get_mut(*i).ok_or(SalFault::Bounds)?,
            (ArrayStep::Field(name), Value::Record(_, fields)) => fields.get_mut(*name).ok_or_else(|| runtime("unknown field"))?,
            _ => return Err(runtime("invalid array destination").into()),
        };
    }
    Ok(place)
}

#[path = "sal_interp_window.rs"]
mod window;

/// Recover an integer width from a sibling without executing an untaken branch.
fn sibling_width<'b>(frame: &Frame, mut bodies: impl Iterator<Item = &'b [Stmt]>) -> Option<TypeExpr> {
    bodies.find_map(|body| {
        let (Stmt::Expr { expr, .. }, init) = body.split_last()? else { return None };
        let ty = match expr {
            Expr::Var(name, _) => {
                if let Some(Stmt::Let { ty, .. }) = init.iter().rev().find(|s| matches!(s, Stmt::Let { name: n, .. } if n == name)) {
                    ty.clone()?
                } else {
                    type_of(frame.get(name).ok()?)?
                }
            }
            Expr::Cast { ty, .. } => ty.clone(),
            _ => return None,
        };
        sal_core::IntWidth::from_type_name(type_name(&ty)).map(|_| ty)
    })
}
