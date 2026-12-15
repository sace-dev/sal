use super::arrays::{check_array_index, check_array_set};
use super::binary::check_binary_operands;
use super::exprs::expr_contains_try;
use super::traits::StructuralTrait;
use super::{FnChecker, effects_from, table};
use crate::ast::{CallArg, Expr, FnSig, Param, ParamMode, Span, TypeExpr};
use crate::builtins::lookup_builtin;

/// Look up the signature and effect set of a core SAL runtime builtin.
pub fn builtin_fn_sig(name: &str) -> Option<FnSig> {
    let spec = lookup_builtin(name)?;
    let span = Span::default();
    Some(FnSig {
        name: spec.name.to_string(),
        type_params: Vec::new(),
        namespace: Vec::new(),
        visibility: crate::ast::Visibility::Public,
        params: spec
            .params
            .iter()
            .map(|(p, ty)| Param {
                mode: ParamMode::Read,
                name: (*p).to_string(),
                ty: TypeExpr::named(*ty),
                span,
            })
            .collect(),
        ret: TypeExpr::named(spec.ret),
        effects: effects_from(spec.effects),
        span,
    })
}

fn check_builtin_variant_payload(
    checker: &mut FnChecker<'_>,
    callee: &str,
    arg: &CallArg,
    expected_inner: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    if let Some(n) = &arg.name {
        checker.push(
            arg.span,
            format!("built-in variant `{callee}` does not accept named argument `{n}`"),
            None,
        );
    }
    if arg.mode == ParamMode::Edit {
        checker.push(
            arg.span,
            format!("cannot pass `edit` argument to built-in variant `{callee}`"),
            None,
        );
    }
    if checker.in_contract && arg.mode == ParamMode::Take {
        checker.push(
            arg.span,
            "cannot move (`take`) a value inside a `requires`/`ensures` contract clause",
            None,
        );
    }
    let payload = match (&arg.mode, &arg.expr) {
        (ParamMode::Take, Expr::Var(vname, vspan)) => {
            // @sace-calls check_take_var
            let ty = checker.check_take_var(vname, *vspan, arg.span, expected_inner);
            // @sace-calls check_not_borrowed
            checker.check_not_borrowed(vname, arg.span, "move (`take`)");
            if !checker.in_contract
                && let Some(id) = checker.locals.get(vname).map(|b| b.id)
            {
                checker.mark_must_moved(vname, id, arg.span);
            }
            ty
        }
        // @sace-calls check_expr_for_sink
        (ParamMode::Take, _) => {
            checker.push(
                arg.span,
                "cannot `take` from non-variable expression; bind or `take` the whole variable",
                None,
            );
            checker.check_expr_for_sink(&arg.expr, expected_inner)
        }
        _ => checker.check_expr_for_sink(&arg.expr, expected_inner),
    }?;
    // @sace-calls check_own_copy
    if arg.mode == ParamMode::Read {
        checker.check_own_copy(&arg.expr, &payload, arg.span, false);
    }
    if !checker.table.type_may_escape(&payload) {
        checker.push(
            arg.span,
            format!("`{callee}` cannot hold borrowed view `{payload}` (it never escapes its owner)"),
            None,
        );
        return None;
    }
    Some(payload)
}

/// Type-check bare built-in `Option`/`Result` variant identifiers (`None`, or invalid bare `Some`/`Ok`/`Err`).
/// Returns `None` if `name` is not a built-in variant constructor.
pub(super) fn check_builtin_variant_var(
    checker: &mut FnChecker<'_>,
    name: &str,
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<Option<TypeExpr>> {
    match name {
        "None" => match expected {
            Some(TypeExpr::Generic { name: gname, args })
                if gname == "Option" && args.len() == 1 =>
            {
                Some(Some(TypeExpr::Generic {
                    name: "Option".to_string(),
                    args: vec![args[0].clone()],
                }))
            }
            Some(other) => {
                checker.push(
                    span,
                    format!("`None` constructs `Option<T>`, cannot match expected type `{other}`"),
                    None,
                );
                Some(None)
            }
            None => {
                checker.push(
                    span,
                    "cannot infer type argument for `None` without an expected `Option<T>` type",
                    Some("add an explicit type annotation, e.g. `let x: Option<Int> = None`".to_string()),
                );
                Some(None)
            }
        },
        "Some" | "Ok" | "Err" => {
            checker.push(
                span,
                format!("variant `{name}` requires 1 argument (write `{name}(...)`)"),
                None,
            );
            Some(None)
        }
        _ => None,
    }
}

/// Type-check built-in `Option`/`Result` constructor calls (`Some(v)`, `None()`, `Ok(v)`, `Err(e)`).
/// Returns `None` if `callee` is not a built-in variant constructor.
pub(super) fn check_builtin_variant_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
    expected: Option<&TypeExpr>,
) -> Option<Option<TypeExpr>> {
    // @sace-calls check_builtin_variant_payload, check_builtin_variant_var
    match callee {
        "None" => {
            if !args.is_empty() {
                checker.push(
                    span,
                    format!("variant `None` expects 0 argument(s), got {}", args.len()),
                    None,
                );
                for arg in args {
                    let _ = checker.check_expr(&arg.expr);
                }
                return Some(None);
            }
            check_builtin_variant_var(checker, "None", span, expected)
        }
        "Ok" if args.is_empty() && matches!(expected, Some(TypeExpr::Generic { name, args })
            if name == "Result" && args.len() == 2 && args[0] == TypeExpr::unit()
                && !checker.table.records.contains_key("Unit")
                && !checker.table.choices.contains_key("Unit")
                && !checker.table.units.contains_key("Unit")) =>
        {
            Some(expected.cloned())
        }
        "Some" | "Ok" | "Err" => {
            if args.len() != 1 {
                checker.push(
                    span,
                    format!("variant `{callee}` expects 1 argument, got {}", args.len()),
                    None,
                );
                for arg in args {
                    let _ = checker.check_expr(&arg.expr);
                }
                return Some(None);
            }
            let arg = &args[0];
            if callee == "Some" {
                let expected_inner = match expected {
                    Some(TypeExpr::Generic { name, args: targs })
                        if name == "Option" && targs.len() == 1 =>
                    {
                        Some(&targs[0])
                    }
                    _ => None,
                };
                let val_ty = check_builtin_variant_payload(checker, callee, arg, expected_inner);
                return Some(val_ty.map(|ty| TypeExpr::Generic {
                    name: "Option".to_string(),
                    args: vec![ty],
                }));
            }
            match expected {
                Some(TypeExpr::Generic { name, args: targs })
                    if name == "Result" && targs.len() == 2 =>
                {
                    let is_ok = callee == "Ok";
                    let inner_hint = if is_ok { &targs[0] } else { &targs[1] };
                    let payload_ty =
                        check_builtin_variant_payload(checker, callee, arg, Some(inner_hint));
                    Some(payload_ty.map(|ty| {
                        let out_args = if is_ok {
                            vec![ty, targs[1].clone()]
                        } else {
                            vec![targs[0].clone(), ty]
                        };
                        TypeExpr::Generic {
                            name: "Result".to_string(),
                            args: out_args,
                        }
                    }))
                }
                Some(other) => {
                    let _ = check_builtin_variant_payload(checker, callee, arg, None);
                    checker.push(
                        span,
                        format!(
                            "`{callee}` constructs `Result<T, E>`, cannot match expected type `{other}`"
                        ),
                        None,
                    );
                    Some(None)
                }
                None => {
                    let _ = check_builtin_variant_payload(checker, callee, arg, None);
                    let missing = if callee == "Ok" {
                        "error type `E`"
                    } else {
                        "ok type `T`"
                    };
                    checker.push(
                        span,
                        format!(
                            "cannot infer {missing} for `{callee}(...)` without an expected `Result<T, E>` type"
                        ),
                        Some(format!(
                            "add an explicit type annotation, e.g. `let r: Result<Int, Int> = {callee}(...)`"
                        )),
                    );
                    Some(None)
                }
            }
        }
        _ => None,
    }
}

/// Type-check fixed-array built-in intrinsics (`arrayLength`, `arrayGet`).
/// Returns `None` if `callee` is not an array built-in.
pub(super) fn check_array_builtin_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
) -> Option<Option<TypeExpr>> {
    // @sace-calls expr_contains_try
    // @sace-calls check_array_set
    // @sace-calls check_array_index
    if callee == "arraySet" {
        return Some(check_array_set(checker, args, span));
    }
    if !matches!(callee, "arrayLength" | "arrayGet") {
        return None;
    }
    let expected_arity = if callee == "arrayLength" { 1 } else { 2 };
    if args.len() != expected_arity {
        checker.push(
            span,
            format!("`{callee}` expects {expected_arity} argument(s), got {}", args.len()),
            None,
        );
        return Some(None);
    }
    for arg in args.iter().filter(|arg| arg.mode != ParamMode::Read) {
        checker.push(arg.span, format!("`{callee}` arguments are `read`, got `{}`", arg.mode), None);
    }
    let Some(arr_ty) = checker.check_expr(&args[0].expr) else {
        return Some(None);
    };
    let TypeExpr::Array { elem, .. } = arr_ty else {
        checker.push(
            args[0].span,
            format!("`{callee}` expects fixed `Array<Item, size>`, got `{arr_ty}`"),
            None,
        );
        return Some(None);
    };
    if callee == "arrayLength" {
        return Some(Some(TypeExpr::named("Int")));
    }
    if checker.table.is_must_type(&elem) && expr_contains_try(&args[1].expr) {
        checker.push(
            span,
            "cannot combine `try` with linear `must` argument in the same call or constructor; bind the `try` result first",
            None,
        );
    }
    check_array_index(checker, "arrayGet", &args[1]);
    Some(Some(*elem))
}

/// `assert(cond: Bool) -> Unit` and polymorphic `assertEq(lhs: T, rhs: T) -> Unit`.
/// A failing assertion traps at run time.
pub(super) fn check_assert_builtin_call(
    checker: &mut FnChecker<'_>,
    callee: &str,
    args: &[CallArg],
    span: Span,
) -> Option<Option<TypeExpr>> {
    let arity = match callee {
        "assert" => 1,
        "assertEq" => 2,
        _ => return None,
    };
    if args.len() != arity {
        checker.push(span, format!("`{callee}` expects {arity} argument(s), got {}", args.len()), None);
        return Some(None);
    }
    for arg in args.iter().filter(|arg| arg.mode != ParamMode::Read) {
        checker.push(arg.span, format!("`{callee}` arguments are `read`, got `{}`", arg.mode), None);
    }
    if let [cond] = args {
        let bool_ty = TypeExpr::named("Bool");
        let saved = checker.spec;
        checker.spec = saved.or(Some(super::loops::SpecContext::Predicate));
        let actual = checker.check_expr_expected(&cond.expr, Some(&bool_ty));
        checker.spec = saved;
        if let Some(ty) = actual
            && !checker.table.types_equal(&ty, &bool_ty)
        {
            checker.push(cond.span, format!("`assert` expects a `Bool` condition, got `{ty}`"), None);
        }
    } else if let [lhs, rhs] = args {
        // Operands are typed exactly like `==`: an untyped literal or `None`/`Ok`/`Err`
        // takes its sibling's type. Comparing secrets leaks them, as with `==`.
        // @sace-calls check_binary_operands
        if let Some((l, r)) = check_binary_operands(checker, &lhs.expr, &rhs.expr, None) {
            if table::contains_secret(checker.table, &l) || table::contains_secret(checker.table, &r) {
                checker.push(
                    span,
                    format!("information-flow violation: `assertEq` cannot compare secret-containing values `{l}` and `{r}`"),
                    Some("declassify or verify secrets via a constant-time boundary helper".to_string()),
                );
            } else if !checker.table.types_equal(&l, &r) {
                checker.push(span, format!("`assertEq` operands must have the same type, got `{l}` and `{r}`"), None);
            } else if let Some(why) = checker.table.structural_trait_violation(&l, StructuralTrait::Eq) {
                // @sace-calls structural_trait_violation
                checker.push(span, format!("cannot `assertEq` values of type `{l}`: {why}"), None);
            }
        }
    }
    Some(Some(TypeExpr::unit()))
}
