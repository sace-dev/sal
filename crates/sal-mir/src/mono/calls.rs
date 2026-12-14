//! Call rewriting: record / variant constructors and user functions (instantiated at their
//! inferred type arguments), typed containers, array / rotate / assert intrinsics and the
//! core runtime builtins, dispatched in the checker's order.

use super::build::call;
use super::expr::{FnCx, Typed};
use super::infer::{Infer, is_integer};
use super::mangle::canon;
use super::MonoResult;
use sal_core::ast::{CallArg, Expr, FnSig, Span, TypeExpr};
use sal_core::checker::{SymbolTable, builtin_fn_sig};

/// Role of one parameter or the result in a typed container signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Role {
    C,
    E,
    K,
    I,
    B,
    Id,
}

use Role::{B, C, E, I, Id, K};

/// `(builtin, container family, parameter roles, result role)` (as in the checker).
const TYPED: &[(&str, &str, &[Role], Role)] = &[
    ("listNew", "List", &[], C), ("listClone", "List", &[C], C), ("listDrop", "List", &[C], B),
    ("listRefCount", "List", &[C], I), ("listPush", "List", &[C, E], I), ("listLength", "List", &[C], I),
    ("listGet", "List", &[C, I], E), ("listSet", "List", &[C, I, E], B),
    ("mapNew", "Map", &[], C), ("mapClone", "Map", &[C], C), ("mapDrop", "Map", &[C], B),
    ("mapRefCount", "Map", &[C], I), ("mapSet", "Map", &[C, K, E], I), ("mapGet", "Map", &[C, K], E),
    ("mapHas", "Map", &[C, K], B), ("mapLength", "Map", &[C], I), ("mapRemove", "Map", &[C, K], B),
    ("mapKeyAt", "Map", &[C, I], K), ("mapValAt", "Map", &[C, I], E),
    ("setNew", "Set", &[], C), ("setClone", "Set", &[C], C), ("setDrop", "Set", &[C], B),
    ("setRefCount", "Set", &[C], I), ("setInsert", "Set", &[C, E], I), ("setContains", "Set", &[C, E], B),
    ("setRemove", "Set", &[C, E], B), ("setLength", "Set", &[C], I), ("setGetAt", "Set", &[C, I], E),
    ("queueNew", "Queue", &[], C), ("queueClone", "Queue", &[C], C), ("queueDrop", "Queue", &[C], B),
    ("queueRefCount", "Queue", &[C], I), ("queuePush", "Queue", &[C, E], I), ("queuePop", "Queue", &[C], E),
    ("queuePeek", "Queue", &[C], E), ("queueLength", "Queue", &[C], I),
    ("poolNew", "Pool", &[], C), ("poolNewBounded", "Pool", &[I], C), ("poolAlloc", "Pool", &[C, E], Id),
    ("poolGet", "Pool", &[C, Id], E), ("poolSet", "Pool", &[C, Id, E], B), ("poolFree", "Pool", &[C, Id], B),
    ("poolIsLive", "Pool", &[C, Id], B), ("poolLength", "Pool", &[C], I), ("poolCapacity", "Pool", &[C], I),
];

/// The concrete type a role denotes for container type `container`.
// @sace-calls named
fn role_ty(role: Role, container: &TypeExpr) -> TypeExpr {
    let args = match container {
        TypeExpr::Generic { args, .. } => args.as_slice(),
        _ => &[],
    };
    let (key, elem) = match args {
        [k, v] => (k.clone(), v.clone()),
        [t] => (t.clone(), t.clone()),
        _ => (TypeExpr::named("Int"), TypeExpr::named("Int")),
    };
    match role {
        C => container.clone(),
        E => elem,
        K => key,
        I => TypeExpr::named("Int"),
        B => TypeExpr::named("Bool"),
        Id => TypeExpr::Generic { name: "Id".to_string(), args: vec![elem] },
    }
}

/// `arg` with its expression replaced (mode, name and span are kept).
pub(crate) fn with_expr(arg: &CallArg, expr: Expr) -> CallArg {
    CallArg { expr, ..arg.clone() }
}

impl FnCx<'_> {
    // @sace-calls canon
    // @sace-calls container_call
    // @sace-calls ctor_call
    // @sace-calls err
    // @sace-calls fn_call
    // @sace-calls intrinsic_call
    // @sace-calls new
    // @sace-calls poly_call
    // @sace-calls sig_args
    // @sace-calls variant_call
    // @sace-calls closure_call
    pub(crate) fn call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        if let Some(out) = self.closure_call(callee, type_args, args, span, exp)? {
            return Ok(out);
        }
        if let Some(out) = self.ctor_call(callee, type_args, args, span, exp)? {
            return Ok(out);
        }
        if let Some(sig) = self.m.table.functions.get(callee).cloned() {
            return self.fn_call(callee, &sig, type_args, args, span, exp);
        }
        if let Some(out) = self.container_call(callee, type_args, args, span, exp)? {
            return Ok(out);
        }
        if let Some(out) = self.poly_call(callee, type_args, args, span, exp)? {
            return Ok(out);
        }
        if let Some(out) = self.variant_call(callee, args, span, exp)? {
            return Ok(out);
        }
        if let Some(out) = self.intrinsic_call(callee, args, span, exp)? {
            return Ok(out);
        }
        let sig = builtin_fn_sig(callee).ok_or_else(|| self.err(format!("unknown function or type `{callee}`")))?;
        let params: Vec<TypeExpr> = sig.params.iter().map(|p| p.ty.clone()).collect();
        let args = self.sig_args(args, &params)?;
        Ok((Expr::Call { callee: callee.to_string(), args, span, type_args: Vec::new() }, canon(&sig.ret)))
    }

    /// Arguments checked against known parameter types.
    // @sace-calls expr
    // @sace-calls with_expr
    pub(crate) fn sig_args(&mut self, args: &[CallArg], params: &[TypeExpr]) -> MonoResult<Vec<CallArg>> {
        let mut out = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let (x, _) = self.expr(&arg.expr, params.get(i))?;
            out.push(with_expr(arg, x));
        }
        Ok(out)
    }

    /// Arguments of a (possibly generic) callee with `slots` `(name, type)`, inferring its
    /// type parameters like the checker: explicit type arguments, then the contextual
    /// type `exp` against `ret`, then each argument in order.
    #[allow(clippy::too_many_arguments)]
    // @sace-calls bind
    // @sace-calls canon
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls instantiate
    // @sace-calls over
    // @sace-calls sub
    // @sace-calls unify_with
    // @sace-calls with_expr
    fn infer_args(
        &mut self,
        params: &[String],
        type_args: &[TypeExpr],
        slots: &[(String, TypeExpr)],
        ret: &TypeExpr,
        args: &[CallArg],
        exp: Option<&TypeExpr>,
        by_name: bool,
    ) -> MonoResult<(Vec<CallArg>, Infer)> {
        let mut infer = Infer::over(params);
        if !params.is_empty() {
            for (param, arg) in params.iter().zip(type_args) {
                infer.bind(param, self.sub(arg));
            }
            if let Some(exp) = exp {
                let mut trial = infer.clone();
                if trial.unify_with(&self.m.table, ret, exp) {
                    infer = trial;
                }
            }
        }
        let mut out = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let slot = match (&arg.name, by_name) {
                (Some(name), true) => slots.iter().find(|(n, _)| n == name),
                _ => slots.get(i),
            };
            let Some((_, slot_ty)) = slot else {
                return Err(self.err(format!("argument {i} has no matching parameter")));
            };
            let expected = if params.is_empty() { Some(canon(slot_ty)) } else { infer.instantiate(slot_ty) };
            let (x, actual) = self.expr(&arg.expr, expected.as_ref())?;
            if expected.is_none() && !infer.unify_with(&self.m.table, slot_ty, &actual) {
                return Err(self.err(format!("argument {i} of type `{actual}` does not match `{slot_ty}`")));
            }
            out.push(with_expr(arg, x));
        }
        Ok((out, infer))
    }

    /// Record and variant constructors; `None` when `callee` constructs neither.
    // @sace-calls apply
    // @sace-calls decl_instance
    // @sace-calls infer_args
    // @sace-calls new
    // @sace-calls variant_target
    fn ctor_call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        let table = &self.m.table;
        let (type_name, params, fields, is_variant) = if let Some(rec) = table.records.get(callee) {
            (callee.to_string(), rec.type_params.clone(), rec.fields.clone(), false)
        } else if let Some(choice) = table.variants_to_choice.get(callee).and_then(|c| table.choices.get(c)) {
            let Some(variant) = choice.variants.iter().find(|v| v.name == callee) else {
                return Ok(None);
            };
            (choice.name.clone(), choice.type_params.clone(), variant.fields.clone(), true)
        } else {
            return Ok(None);
        };
        let self_ty = SymbolTable::decl_self_type(&type_name, &params);
        let slots: Vec<(String, TypeExpr)> = fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
        let (args, infer) = self.infer_args(&params, type_args, &slots, &self_ty, args, exp, true)?;
        let ty = infer.apply(&self.symbol, &self_ty)?;
        let target = match (is_variant, &ty) {
            (true, _) => self.m.variant_target(&ty, callee)?,
            (false, TypeExpr::Generic { args: targs, .. }) => self.m.decl_instance(&type_name, targs)?,
            (false, _) => callee.to_string(),
        };
        Ok(Some((Expr::Call { callee: target, args, span, type_args: Vec::new() }, ty)))
    }

    /// A user function call, instantiating a generic callee.
    // @sace-calls apply
    // @sace-calls args
    // @sace-calls fn_instance
    // @sace-calls infer_args
    // @sace-calls new
    fn fn_call(&mut self, callee: &str, sig: &FnSig, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let slots: Vec<(String, TypeExpr)> = sig.params.iter().map(|p| (p.name.clone(), p.ty.clone())).collect();
        let (args, infer) = self.infer_args(&sig.type_params, type_args, &slots, &sig.ret, args, exp, false)?;
        let ret = infer.apply(&self.symbol, &sig.ret)?;
        let target = if sig.type_params.is_empty() {
            callee.to_string()
        } else {
            let targs = infer.args(&self.symbol)?;
            self.m.fn_instance(callee, &targs)?
        };
        Ok((Expr::Call { callee: target, args, span, type_args: Vec::new() }, ret))
    }

    /// Typed (`List<T>` ...) and legacy (`Int` handle) container builtins.
    // @sace-calls canon
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls lower_type_args
    // @sace-calls role_ty
    // @sace-calls sub
    // @sace-calls with_expr
    fn container_call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        let Some(&(_, family, roles, ret)) = TYPED.iter().find(|(n, ..)| *n == callee) else {
            return Ok(None);
        };
        let Some(sig) = builtin_fn_sig(callee) else {
            return Ok(None);
        };
        let mut out = Vec::with_capacity(args.len());
        let container = if roles.first() == Some(&C) {
            let first = args.first().ok_or_else(|| self.err(format!("`{callee}` needs a container argument")))?;
            let (x, ty) = self.expr(&first.expr, None)?;
            out.push(with_expr(first, x));
            matches!(&ty, TypeExpr::Generic { name, .. } if name == family).then_some(ty)
        } else if !type_args.is_empty() {
            Some(TypeExpr::Generic { name: family.to_string(), args: type_args.iter().map(|t| self.sub(t)).collect() })
        } else {
            match exp {
                Some(ty @ TypeExpr::Generic { name, .. }) if name == family => Some(canon(ty)),
                _ => None,
            }
        };
        let (params, ret_ty): (Vec<TypeExpr>, TypeExpr) = match &container {
            Some(c) => (roles.iter().map(|r| role_ty(*r, c)).collect(), role_ty(ret, c)),
            None => (sig.params.iter().map(|p| p.ty.clone()).collect(), canon(&sig.ret)),
        };
        for (i, arg) in args.iter().enumerate().skip(out.len()) {
            let (x, _) = self.expr(&arg.expr, params.get(i))?;
            out.push(with_expr(arg, x));
        }
        let type_args = self.lower_type_args(type_args)?;
        Ok(Some((Expr::Call { callee: callee.to_string(), args: out, span, type_args }, ret_ty)))
    }

    /// Explicit type arguments, substituted and lowered.
    // @sace-calls lower_ty
    // @sace-calls sub
    pub(crate) fn lower_type_args(&mut self, type_args: &[TypeExpr]) -> MonoResult<Vec<TypeExpr>> {
        type_args.iter().map(|t| {
            let ty = self.sub(t);
            self.m.lower_ty(&ty)
        }).collect()
    }

    /// `arrayLength` / `arrayGet` / `arraySet`, `rotateLeft` / `rotateRight`, `assert` and
    /// `assertEq` (which compares structurally through `__sal_eq_<T>` when needed).
    // @sace-calls call
    // @sace-calls canon
    // @sace-calls eq_class
    // @sace-calls eq_expr
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls is_integer
    // @sace-calls is_native
    // @sace-calls named
    // @sace-calls new
    // @sace-calls operands
    // @sace-calls with_expr
    fn intrinsic_call(&mut self, callee: &str, args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        let rebuild = |args: Vec<CallArg>| Expr::Call { callee: callee.to_string(), args, span, type_args: Vec::new() };
        let unit = TypeExpr::unit();
        let out = match (callee, args) {
            ("arrayLength", [a]) => (rebuild(vec![with_expr(a, self.expr(&a.expr, None)?.0)]), TypeExpr::named("Int")),
            ("arrayGet", [a, i]) => {
                let (x, ty) = self.expr(&a.expr, None)?;
                let (ix, _) = self.expr(&i.expr, None)?;
                let TypeExpr::Array { elem, .. } = ty else { return Err(self.err("`arrayGet` on a non-array")) };
                (rebuild(vec![with_expr(a, x), with_expr(i, ix)]), canon(&elem))
            }
            ("arraySet" | "sliceSet", [a, i, v]) => {
                let (x, ty) = self.expr(&a.expr, None)?;
                let (ix, _) = self.expr(&i.expr, None)?;
                let elem = match ty {
                    TypeExpr::Array { elem, .. } => Some(canon(&elem)),
                    TypeExpr::Generic { name, args } if name == "Slice" => args.first().map(canon),
                    _ => None,
                };
                let (vx, _) = self.expr(&v.expr, elem.as_ref())?;
                (rebuild(vec![with_expr(a, x), with_expr(i, ix), with_expr(v, vx)]), unit)
            }
            ("rotateLeft" | "rotateRight", [v, c]) => {
                let (x, ty) = self.expr(&v.expr, exp.filter(|t| is_integer(t)))?;
                let (cx, _) = self.expr(&c.expr, Some(&ty))?;
                (rebuild(vec![with_expr(v, x), with_expr(c, cx)]), ty)
            }
            ("min" | "max", [a, b]) => {
                use super::derive::HelperKind;
                let kind = if callee == "min" { HelperKind::Min } else { HelperKind::Max };
                let ((x, ty), (y, _)) = self.operands(&a.expr, &b.expr, exp.filter(|t| is_integer(t)))?;
                (call(&self.m.helper(kind, &ty)?, vec![x, y]), ty)
            }
            ("wrappingAdd" | "wrappingSub" | "wrappingMul", [a, b]) => {
                let ((x, ty), (y, _)) = self.operands(&a.expr, &b.expr, exp.filter(|t| is_integer(t)))?;
                (rebuild(vec![with_expr(a, x), with_expr(b, y)]), ty)
            }
            ("popCount" | "leadingZeros" | "trailingZeros", [v]) => (rebuild(vec![with_expr(v, self.expr(&v.expr, None)?.0)]), TypeExpr::named("Int")),
            ("assert", [c]) => (rebuild(vec![with_expr(c, self.expr(&c.expr, Some(&TypeExpr::named("Bool")))?.0)]), unit),
            ("assertEq", [l, r]) => {
                let ((lx, lt), (rx, _)) = self.operands(&l.expr, &r.expr, None)?;
                if self.m.eq_class(&lt).is_native() {
                    (rebuild(vec![with_expr(l, lx), with_expr(r, rx)]), unit)
                } else {
                    let eq = self.m.eq_expr(&lt, lx, rx)?;
                    (call("assert", vec![eq]), unit)
                }
            }
            _ => return Ok(None),
        };
        Ok(Some(out))
    }
}
