//! Record and choice-variant constructors, including generic instantiation
//! (`Box(value: 1)`, `Box<Int32>(value: 1)`, `let p: Pair<Int, String> = Both(...)`).

use super::alias::record_arg_access;
use super::calls::CallAliasTracker;
use super::exprs::collect_expr_root_vars;
use super::generics::Infer;
use super::{FnChecker, SymbolTable};
use crate::ast::{CallArg, Expr, Field, ParamMode, Span, TypeExpr};
use std::collections::BTreeSet;

/// One constructor being checked: what it builds and how its type parameters are inferred.
struct Ctor<'c> {
    kind: &'c str,
    callee: &'c str,
    infer: Option<Infer>,
}

impl<'a> FnChecker<'a> {
    /// Checks a value-sink argument (`read` or `take` into a record/choice/Option/Result
    /// constructor): rejects `take` in contracts or from non-variables, enforces borrow and
    /// linearity moves, and checks `Own<T>` copies on `read`.
    // @sace-calls check_take_var
    // @sace-calls check_not_borrowed
    // @sace-calls mark_must_moved
    // @sace-calls check_expr_for_sink
    // @sace-calls check_own_copy
    pub(super) fn check_value_sink_arg(&mut self, arg: &CallArg, expected: Option<&TypeExpr>) -> Option<TypeExpr> {
        if self.in_contract && arg.mode == ParamMode::Take {
            self.push(arg.span, "cannot move (`take`) a value inside a `requires`/`ensures` contract clause", None);
        }
        let arg_ty = match (&arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(vname, vspan)) => {
                let ty = self.check_take_var(vname, *vspan, arg.span, expected);
                self.check_not_borrowed(vname, arg.span, "move (`take`)");
                if !self.in_contract && let Some(id) = self.locals.get(vname).map(|b| b.id) {
                    self.mark_must_moved(vname, id, arg.span);
                }
                ty
            }
            (ParamMode::Take, _) => {
                self.push(
                    arg.span,
                    "cannot `take` from non-variable expression; bind or `take` the whole variable",
                    None,
                );
                self.check_expr_for_sink(&arg.expr, expected)
            }
            _ => self.check_expr_for_sink(&arg.expr, expected),
        };
        if let (ParamMode::Read, Some(ty)) = (arg.mode, &arg_ty) {
            self.check_own_copy(&arg.expr, ty, arg.span, false);
        }
        arg_ty
    }

    // @sace-calls collect_expr_root_vars
    // @sace-calls check_expr_for_sink
    // @sace-calls resolve
    // @sace-calls unify
    fn check_ctor_arg(
        &mut self,
        ctor: &mut Ctor<'_>,
        ef: &Field,
        arg: &CallArg,
        seen_roots: &mut BTreeSet<String>,
        taken_roots: &mut BTreeSet<String>,
    ) -> bool {
        let (kind, callee) = (ctor.kind, ctor.callee);
        // A field whose type still mentions an unbound type parameter is checked without
        // an expected type and then unified with the argument's type.
        let expected = match &ctor.infer {
            Some(infer) => infer.resolve(&ef.ty),
            None => Some(ef.ty.clone()),
        };
        if arg.mode == ParamMode::Edit {
            self.push(arg.span, format!("cannot pass `edit` argument in {kind} `{callee}` constructor"), None);
        }
        let before_arg_moved = self.moved_ids.clone();
        // @sace-calls check_value_sink_arg
        let arg_ty = self.check_value_sink_arg(arg, expected.as_ref());
        let mut arg_roots = BTreeSet::new();
        collect_expr_root_vars(&arg.expr, &mut arg_roots);
        for root in &arg_roots {
            if taken_roots.contains(root) {
                self.push(
                    arg.span,
                    format!("MVS aliasing violation: `{root}` cannot be accessed while moved via `take` in the same {kind} `{callee}` constructor"),
                    None,
                );
            }
        }
        for prev_root in seen_roots.iter() {
            if let Some(b) = self.locals.get(prev_root)
                && !before_arg_moved.contains(&b.id)
                && self.moved_ids.contains(&b.id)
            {
                self.push(
                    arg.span,
                    format!("MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same {kind} `{callee}` constructor"),
                    None,
                );
            }
        }
        if let (ParamMode::Take, Expr::Var(vname, _)) = (&arg.mode, &arg.expr) {
            taken_roots.insert(vname.clone());
        }
        for root in &arg_roots {
            if let Some(b) = self.locals.get(root)
                && !before_arg_moved.contains(&b.id)
                && self.moved_ids.contains(&b.id)
            {
                taken_roots.insert(root.clone());
            }
        }
        seen_roots.extend(arg_roots);
        if let Some(actual) = &arg_ty {
            let ok = match (&mut ctor.infer, &expected) {
                // @sace-calls type_assignable
                (_, Some(want)) => {
                let ok = self.table.type_assignable(actual, want);
                if ok {
                    // @sace-calls check_refined_const_expr
                    super::refined::check_refined_const_expr(self, &arg.expr, want, arg.span);
                }
                ok
            }
                (Some(infer), None) => infer.unify(self.table, &ef.ty, actual),
                (None, None) => true,
            };
            if !ok {
                self.push(arg.span, format!("field `{}` of `{callee}` expects `{}`, got `{actual}`", ef.name, ef.ty), None);
            }
        }
        arg_ty.as_ref().is_some_and(|t| self.table.is_must_type(t))
            || expected.as_ref().is_some_and(|t| self.table.is_must_type(t))
    }

    // @sace-calls check_ctor_arg, check_try_with_must_args, collect_expr_root_vars
    // @sace-calls record_arg_access
    fn check_record_ctor(&mut self, ctor: &mut Ctor<'_>, fields: &[Field], args: &[CallArg], span: Span) {
        let (kind, callee) = (ctor.kind, ctor.callee);
        if args.len() != fields.len() {
            self.push(span, format!("{kind} `{callee}` expects {} field(s), got {}", fields.len(), args.len()), None);
        }
        let mut aliases = CallAliasTracker::default();
        let mut seen_fields = BTreeSet::new();
        let mut seen_roots = BTreeSet::new();
        let mut taken_roots = BTreeSet::new();
        let mut arg_is_must = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let expected_field = match &arg.name {
                Some(n) => fields.iter().find(|f| f.name == *n),
                None => fields.get(i),
            };
            let Some(ef) = expected_field else {
                if let Some(n) = &arg.name {
                    self.push(arg.span, format!("{kind} `{callee}` has no field `{n}`"), None);
                }
                let ty = self.check_expr(&arg.expr);
                collect_expr_root_vars(&arg.expr, &mut seen_roots);
                arg_is_must.push(ty.as_ref().is_some_and(|t| self.table.is_must_type(t)));
                continue;
            };
            if !seen_fields.insert(ef.name.clone()) {
                self.push(arg.span, format!("duplicate field `{}` in {kind} `{callee}` constructor", ef.name), None);
            }
            let is_must = self.check_ctor_arg(ctor, ef, arg, &mut seen_roots, &mut taken_roots);
            arg_is_must.push(is_must);
            // Nested `edit` arguments and branch assignments alias sibling fields exactly as
            // in a call; whole-variable `take` conflicts are reported by `check_ctor_arg`.
            if arg.mode != ParamMode::Take {
                record_arg_access(self, callee, arg, ParamMode::Read, &mut aliases);
            }
        }
        self.check_try_with_must_args(args, &arg_is_must, span);
        if args.len() == fields.len() {
            for f in fields {
                if !seen_fields.contains(&f.name) {
                    self.push(span, format!("missing field `{}` in {kind} `{callee}` constructor", f.name), None);
                }
            }
        }
    }

    /// Type of a bare payload-free variant (`Red`, `Nothing`). A generic choice's type
    /// arguments come from the expected type (`let n: Maybe<Int> = Nothing`).
    // @sace-calls decl_type_params
    pub(super) fn variant_value_type(
        &mut self,
        variant: &str,
        choice_name: &str,
        expected: Option<&TypeExpr>,
        span: Span,
    ) -> Option<TypeExpr> {
        if self.table.decl_type_params(choice_name).is_none_or(<[String]>::is_empty) {
            return Some(TypeExpr::named(choice_name));
        }
        match expected {
            Some(ty @ TypeExpr::Generic { name, .. }) if name == choice_name => Some(ty.clone()),
            _ => {
                self.push(
                    span,
                    format!("cannot infer the type arguments of generic choice `{choice_name}` for variant `{variant}`"),
                    Some(format!("add a type annotation, e.g. `let x: {choice_name}<...> = {variant}`")),
                );
                None
            }
        }
    }

    /// Record and variant constructors; `None` when `callee` constructs neither.
    // @sace-calls check_record_ctor
    // @sace-calls begin_inference
    // @sace-calls finish_inference
    // @sace-calls decl_self_type
    pub(super) fn check_ctor_call(
        &mut self,
        callee: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<Option<TypeExpr>> {
        let (kind, type_name, params, fields) = if let Some(rec) = self.table.records.get(callee) {
            ("record", callee.to_string(), rec.type_params.clone(), rec.fields.clone())
        } else {
            let choice_name = self.table.variants_to_choice.get(callee)?;
            let choice = self.table.choices.get(choice_name)?;
            let variant = choice.variants.iter().find(|v| v.name == callee)?;
            ("variant", choice.name.clone(), choice.type_params.clone(), variant.fields.clone())
        };
        let self_ty = SymbolTable::decl_self_type(&type_name, &params);
        let infer = self.begin_inference(callee, &params, type_args, &self_ty, expected, span);
        let mut ctor = Ctor { kind, callee, infer };
        self.check_record_ctor(&mut ctor, &fields, args, span);
        Some(self.finish_inference(callee, ctor.infer.as_ref(), &self_ty, span))
    }
}
