//! Exclusive views use copy-in/out like other interpreter edit parameters.
//! Resolve bounds exactly once, before evaluating subsequent operands.

use super::super::{Flow, Frame, Interpreter};
use super::array_slot;
use crate::sal_interp::{SalFault, Value, runtime};
use crate::sal_interp::ops::type_of;
use sal_core::Expr;
use sal_core::ast::CallArg;
use std::ops::Range;

pub(super) struct Window<'a> {
    root: &'a Expr,
    range: Range<usize>,
}

impl Window<'_> {
    /// Reacquire storage after the callee returns: no Rust borrow of the
    /// caller frame survives evaluation of other operands or the call.
    pub(super) fn items<'a>(&self, frame: &'a mut Frame) -> Flow<&'a mut [Value]> {
        let Value::List(items) = frame.place(self.root)? else {
            return Err(runtime("expected slice storage").into());
        };
        Ok(items.get_mut(self.range.clone()).ok_or(SalFault::Bounds)?)
    }
}

impl Interpreter<'_> {
    /// Normalize nested subviews into one absolute range in the root place.
    /// An empty window at the end of the backing array is valid.
    pub(super) fn edit_window<'a>(
        &mut self,
        frame: &mut Frame,
        expr: &'a Expr,
    ) -> Flow<Window<'a>> {
        self.step()?;
        if let Expr::Call { callee, args, .. } = expr {
            match (callee.as_str(), args.as_slice()) {
                ("asEditSlice", [a]) => return self.edit_window(frame, &a.expr),
                ("subSliceEdit", [s, lo, hi]) => {
                    let mut window = self.edit_window(frame, &s.expr)?;
                    let start = self.expr(frame, &lo.expr, None)?;
                    let end = self.expr(frame, &hi.expr, None)?;
                    let start = array_slot(&start).ok_or(SalFault::Bounds)?;
                    let end = array_slot(&end).ok_or(SalFault::Bounds)?;
                    if start > end || end > window.range.len() {
                        return Err(SalFault::Bounds.into());
                    }
                    let base = window.range.start;
                    window.range = base + start..base + end;
                    return Ok(window);
                }
                _ => return Err(runtime("invalid edit slice").into()),
            }
        }
        let Value::List(items) = frame.place(expr)? else {
            return Err(runtime("expected array or slice").into());
        };
        Ok(Window { root: expr, range: 0..items.len() })
    }

    pub(super) fn slice_set(&mut self, frame: &mut Frame, args: &[CallArg]) -> Flow {
        let [s, i, v] = args else {
            return Err(runtime("sliceSet expects three arguments").into());
        };
        // Resolve the range before the index but delay the element bounds
        // fault until the value has run, matching native arraySet ordering.
        let window = self.edit_window(frame, &s.expr)?;
        let index = array_slot(&self.expr(frame, &i.expr, None)?);
        let hint = window.items(frame)?.first().and_then(type_of);
        let value = self.expr(frame, &v.expr, hint.as_ref())?;
        let items = window.items(frame)?;
        *index.and_then(|i| items.get_mut(i)).ok_or(SalFault::Bounds)? = value;
        Ok(Value::Unit)
    }
}
