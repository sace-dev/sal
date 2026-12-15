//! Monomorphization lowering for built-in type methods and type-namespace UFCS calls.
//!
//! Desugars `receiver.method(args...)` into canonical `Expr::Call` nodes so every downstream pass
//! (MIR, direct ownership, scope release, FIR, JIT, AOT, LLVM, WASM, source emitters, Lean) works
//! automatically with zero method-specific code.

use super::expr::{FnCx, Typed};
use super::mangle::canon;
use super::MonoResult;
use sal_core::ast::{BinOp, CallArg, Expr, ParamMode, Span, Stmt, TypeExpr};
use sal_core::builtins::lookup_builtin;
use sal_core::builtins::methods::{
    builtin_method_edits_receiver, builtin_method_return_type, lookup_builtin_method, ufcs_callee_name,
};

fn is_nominal_type(table: &sal_core::checker::SymbolTable, ty: &TypeExpr) -> bool {
    let name = match ty {
        TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => n.as_str(),
        _ => return false,
    };
    table.records.contains_key(name)
        || table.choices.contains_key(name)
        || table.units.contains_key(name)
}

fn resolve_ufcs(
    table: &sal_core::checker::SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
) -> Option<(String, ParamMode, TypeExpr)> {
    if !is_nominal_type(table, recv_ty) {
        return None;
    }
    let callee = ufcs_callee_name(recv_ty, method)?;
    let sig = table.functions.get(&callee)?;
    let mode = sig.params.first()?.mode;
    Some((callee, mode, canon(&sig.ret)))
}

fn is_interface_or_fn_field(table: &sal_core::checker::SymbolTable, rt: &TypeExpr, method: &str) -> bool {
    if let TypeExpr::Named(n) = rt
        && table.interfaces.contains_key(n)
    {
        return true;
    }
    table
        .record_instance(rt)
        .and_then(|(_, fs)| fs.into_iter().find(|f| f.name == method))
        .is_some_and(|f| matches!(canon(&f.ty), TypeExpr::Fn { .. }))
}

impl FnCx<'_> {
    fn block_tail_expr(stmts: &[Stmt]) -> Option<&Expr> {
        match stmts.last() {
            Some(Stmt::Expr { expr, .. }) => Some(expr),
            _ => None,
        }
    }

    /// Pure type peek for receiver dispatch, avoiding re-lowering `receiver` in the common case.
    // @sace-calls block_tail_expr
    // @sace-calls resolve_ufcs
    fn peek_receiver_ty(&self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::StrLit(..) => Some(TypeExpr::named("String")),
            Expr::BoolLit(..) => Some(TypeExpr::named("Bool")),
            Expr::Var(name, _) => self.local(name),
            Expr::UnitWrap { unit, .. } => Some(TypeExpr::named(unit)),
            Expr::Cast { ty, .. } => Some(self.sub(ty)),
            Expr::Binary { op: BinOp::Add, lhs, .. } => self.peek_receiver_ty(lhs),
            Expr::FieldAccess { base, field, .. } => {
                let base_ty = self.peek_receiver_ty(base)?;
                let (_, fields) = self.m.table.record_instance(&base_ty)?;
                fields.into_iter().find(|f| f.name == *field).map(|f| canon(&f.ty))
            }
            Expr::ArrayLit { elements, repeat, .. } => {
                let elem = self.peek_receiver_ty(elements.first()?)?;
                let size = repeat.unwrap_or(elements.len());
                Some(TypeExpr::Array { elem: Box::new(elem), size })
            }
            Expr::Try { expr: inner, .. } => match self.peek_receiver_ty(inner)? {
                TypeExpr::Generic { name, args } if name == "Option" || name == "Result" => {
                    args.into_iter().next()
                }
                _ => None,
            },
            Expr::Call { callee, type_args, .. } => {
                if let Some(record) = self.m.table.records.get(callee) {
                    if record.type_params.is_empty() {
                        return Some(TypeExpr::named(callee));
                    }
                    if record.type_params.len() == type_args.len() {
                        let args = type_args.iter().map(|t| self.sub(t)).collect();
                        return Some(TypeExpr::Generic { name: callee.clone(), args });
                    }
                    return None;
                }
                if let Some(sig) = self.m.table.functions.get(callee) {
                    let ret = canon(&sig.ret);
                    if sig.type_params.is_empty() && !ret.has_type_param() {
                        return Some(ret);
                    }
                    return None;
                }
                if let Some(spec) = lookup_builtin(callee)
                    && spec.container.is_none()
                {
                    return Some(TypeExpr::named(spec.ret));
                }
                None
            }
            Expr::MethodCall { receiver, method, .. } => {
                let base_ty = self.peek_receiver_ty(receiver)?;
                if let Some(builtin) = lookup_builtin_method(&base_ty, method) {
                    return builtin_method_return_type(&base_ty, builtin);
                }
                let (_, _, ret) = resolve_ufcs(&self.m.table, &base_ty, method)?;
                if !ret.has_type_param() { Some(ret) } else { None }
            }
            Expr::If { then_body, .. } => Self::block_tail_expr(then_body).and_then(|e| self.peek_receiver_ty(e)),
            Expr::Match { arms, .. } => arms
                .first()
                .and_then(|a| Self::block_tail_expr(&a.body))
                .and_then(|e| self.peek_receiver_ty(e)),
            _ => None,
        }
    }

    // @sace-calls call
    fn desugar_to_call(
        &mut self,
        callee: &str,
        mode: ParamMode,
        receiver: &Expr,
        args: &[CallArg],
        span: Span,
        exp: Option<&TypeExpr>,
    ) -> MonoResult<Typed> {
        let mut full_args = Vec::with_capacity(args.len() + 1);
        full_args.push(CallArg {
            mode,
            name: None,
            expr: receiver.clone(),
            span: receiver.span(),
        });
        full_args.extend(args.iter().cloned());
        self.call(callee, &[], &full_args, span, exp)
    }

    // @sace-calls is_interface_or_fn_field
    // @sace-calls resolve_ufcs
    // @sace-calls desugar_to_call
    pub(crate) fn try_lower_method_for_ty(
        &mut self,
        rt: &TypeExpr,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
        exp: Option<&TypeExpr>,
    ) -> MonoResult<Option<Typed>> {
        if is_interface_or_fn_field(&self.m.table, rt, method) {
            return Ok(None);
        }
        if let Some(builtin) = lookup_builtin_method(rt, method) {
            let mode = if builtin_method_edits_receiver(builtin) { ParamMode::Edit } else { ParamMode::Read };
            return self.desugar_to_call(builtin, mode, receiver, args, span, exp).map(Some);
        }
        if let Some((callee, mode, _)) = resolve_ufcs(&self.m.table, rt, method) {
            return self.desugar_to_call(&callee, mode, receiver, args, span, exp).map(Some);
        }
        Ok(None)
    }

    // @sace-calls peek_receiver_ty
    // @sace-calls try_lower_method_for_ty
    pub(crate) fn try_lower_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
        exp: Option<&TypeExpr>,
    ) -> MonoResult<Option<Typed>> {
        let Some(rt) = self.peek_receiver_ty(receiver) else {
            return Ok(None);
        };
        self.try_lower_method_for_ty(&rt, receiver, method, args, span, exp)
    }
}
