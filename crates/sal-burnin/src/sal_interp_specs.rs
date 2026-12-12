use super::{
    Bindings, Flow, Frame, Interpreter, SalFault, Value, boolean, make_int, runtime, type_name,
    type_of,
};
use sal_core::ast::CallArg;
use sal_core::{Expr, Stmt, TypeExpr};

impl Interpreter<'_> {
    pub(super) fn range_limits(
        &mut self,
        frame: &mut Frame,
        bounds: (&Expr, &Expr),
    ) -> Flow<(TypeExpr, i128, i128)> {
        let (start, end) = bounds;
        let (first, last) = if start.is_untyped_numeric() && !end.is_untyped_numeric() {
            let last = self.expr(frame, end, None)?;
            (self.expr(frame, start, type_of(&last).as_ref())?, last)
        } else {
            let first = self.expr(frame, start, None)?;
            let last = self.expr(frame, end, type_of(&first).as_ref())?;
            (first, last)
        };
        let (Some(ty), Some(index), Some(stop)) =
            (type_of(&first), first.integer(), last.integer())
        else {
            return Err(runtime("`for` range bounds must be integers").into());
        };
        Ok((ty, index, stop))
    }

    pub(super) fn eval_spec(&mut self, frame: &mut Frame, name: &str, args: &[CallArg]) -> Flow {
        if let [inv] = args
            && name == "$spec.invariant"
        {
            if !boolean(self.expr(frame, &inv.expr, None)?)? {
                return Err(SalFault::Contract.into());
            }
            return Ok(Value::Unit);
        }
        let [lo, hi, pred] = args else {
            return Err(runtime("invalid predicate").into());
        };
        let var = pred
            .name
            .as_ref()
            .ok_or_else(|| runtime("missing binder"))?;
        let (ty, start, end) = self.range_limits(frame, (&lo.expr, &hi.expr))?;
        let all = name == "$spec.forall";
        for index in start..end {
            self.step()?;
            let value = make_int(index, type_name(&ty)).ok_or(SalFault::Overflow)?;
            let saved = frame.enter(Bindings::from([(var.clone(), value)]));
            let result = self.expr(frame, &pred.expr, None);
            frame.leave(saved);
            if boolean(result?)? != all {
                return Ok(Value::Bool(!all));
            }
        }
        Ok(Value::Bool(all))
    }

    pub(super) fn check_loop_head<'a>(
        &mut self,
        frame: &mut Frame,
        cond: &Expr,
        mut body: &'a [Stmt],
        previous: &mut Option<i128>,
    ) -> Flow<Option<&'a [Stmt]>> {
        while let [
            Stmt::Expr {
                expr: Expr::Call { callee, args, .. },
                ..
            },
            rest @ ..,
        ] = body
        {
            if callee != "$spec.invariant" { break; }
            self.eval_spec(frame, callee, args)?;
            body = rest;
        }
        if !boolean(self.expr(frame, cond, None)?)? {
            return Ok(None);
        }
        if let [Stmt::Expr { expr: Expr::Call { callee, args, .. }, .. }, rest @ ..] = body
            && callee == "$spec.decreases"
            && let [arg] = args.as_slice()
        {
            let n = self.expr(frame, &arg.expr, None)?.integer().ok_or_else(|| runtime("invalid measure"))?;
            if n < 0 || previous.is_some_and(|old| old <= n) {
                return Err(SalFault::Contract.into());
            }
            *previous = Some(n);
            body = rest;
        }
        Ok(Some(body))
    }
}
