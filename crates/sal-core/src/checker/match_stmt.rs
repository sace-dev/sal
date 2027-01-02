use super::branch_expr::{BranchValues, check_branch_body};
use super::{FnChecker, LocalBinding, ScopeState};
use crate::ast::{Expr, MatchArm, Pattern, Span, TypeExpr};
use std::collections::BTreeSet;

pub fn check_block_local_must_leaks(
    checker: &mut FnChecker<'_>,
    before: &ScopeState,
    span: Span,
) {
    let leaked: Vec<(String, TypeExpr, Span)> = checker
        .locals
        .iter()
        .filter(|(name, b)| {
            let is_local = before.locals.get(*name).is_none_or(|orig| orig.id != b.id);
            is_local && b.is_must && !checker.is_must_covered(b.id)
        })
        .map(|(n, b)| (n.clone(), b.ty.clone(), b.span))
        .collect();
    for (name, ty, bspan) in leaked {
        checker.push(
            span,
            format!(
                "linear `must` value `{name}: {ty}` (bound at line {}) was not consumed before block exit",
                bspan.line
            ),
            Some(super::hints::consume_hint(&name, &ty)),
        );
    }
}

fn bind_pattern_fields(
    checker: &mut FnChecker<'_>,
    variant_name: &str,
    field_tys: &[TypeExpr],
    bindings: &[String],
    arm_span: Span,
) {
    if bindings.len() != field_tys.len() {
        checker.push(
            arm_span,
            format!(
                "variant `{variant_name}` expects {} binding(s), got {}",
                field_tys.len(),
                bindings.len()
            ),
            None,
        );
    }
    let mut seen_bindings = BTreeSet::new();
    for (bname, fty) in bindings.iter().zip(field_tys.iter()) {
        if bname != "_" && !seen_bindings.insert(bname.clone()) {
            checker.push(
                arm_span,
                format!("duplicate binding `{bname}` in pattern `{variant_name}`"),
                None,
            );
        }
        if let Some(prev) = checker.locals.get(bname).cloned()
            && prev.is_must
            && !checker.moved_ids.contains(&prev.id)
        {
            checker.push(
                arm_span,
                format!(
                    "pattern binding `{bname}` cannot shadow unconsumed linear `must` value (bound at line {})",
                    prev.span.line
                ),
                Some(super::hints::shadow_hint(bname, &prev.ty)),
            );
        }
        let is_must = checker.table.is_must_type(fty);
        let id = checker.next_binding_id;
        checker.next_binding_id += 1;
        checker.locals.insert(
            bname.clone(),
            LocalBinding {
                id,
                ty: fty.clone(),
                mutable: false,
                is_must,
                span: arm_span,
                // Pattern bindings live in the arm's block.
                scope: checker.depth + 1,
            },
        );
    }
}

fn check_variant_pattern(
    checker: &mut FnChecker<'_>,
    scr_ty: Option<&TypeExpr>,
    name: &str,
    bindings: &[String],
    arm_span: Span,
) {
    // Generic instantiations (`Pair<Int, String>`) bind payloads at their concrete types.
    // @sace-calls choice_instance
    if let Some((choice_name, variants)) = scr_ty.and_then(|t| checker.table.choice_instance(t)) {
        if let Some(variant) = variants.iter().find(|v| v.name == name) {
            let tys: Vec<TypeExpr> = variant.fields.iter().map(|f| f.ty.clone()).collect();
            bind_pattern_fields(checker, name, &tys, bindings, arm_span);
        } else {
            checker.push(arm_span, format!("unknown variant `{name}` for choice `{choice_name}`"), None);
        }
        return;
    }
    match scr_ty {
        Some(TypeExpr::Named(choice_name)) => {
            checker.push(
                arm_span,
                format!("variant pattern `{name}` does not match scrutinee of type `{choice_name}`"),
                None,
            );
        }
        Some(TypeExpr::Generic { name: gname, args })
            if gname == "Option" && args.len() == 1 =>
        {
            match name {
                "Some" => bind_pattern_fields(checker, name, &args[..1], bindings, arm_span),
                "None" => bind_pattern_fields(checker, name, &[], bindings, arm_span),
                _ => checker.push(arm_span, format!("unknown variant `{name}` for `Option`"), None),
            }
        }
        Some(TypeExpr::Generic { name: gname, args })
            if gname == "Result" && args.len() == 2 =>
        {
            match name {
                "Ok" => bind_pattern_fields(checker, name, &args[..1], bindings, arm_span),
                "Err" => bind_pattern_fields(checker, name, &args[1..2], bindings, arm_span),
                _ => checker.push(arm_span, format!("unknown variant `{name}` for `Result`"), None),
            }
        }
        Some(other) => {
            checker.push(
                arm_span,
                format!("variant pattern `{name}` does not match scrutinee of type `{other}`"),
                None,
            );
        }
        None => {}
    }
}

fn check_int_pattern(
    checker: &mut FnChecker<'_>,
    scr_ty: Option<&TypeExpr>,
    n: crate::numeric::wide::WideInt,
    arm_span: Span,
) {
    match scr_ty {
        Some(TypeExpr::Named(tname)) => {
            if let Some(width) = checker.table.alias_base_width(&TypeExpr::Named(tname.clone())) {
                if n < width.min_val() || n > width.wide_max() {
                    checker.push(
                        arm_span,
                        format!(
                            "integer pattern `{n}` is out of range for `{tname}` (valid range {}..={})",
                            width.min_val(),
                            width.wide_max()
                        ),
                        None,
                    );
                }
            } else {
                checker.push(
                    arm_span,
                    format!("integer pattern `{n}` does not match scrutinee of type `{tname}`"),
                    None,
                );
            }
        }
        Some(other) => {
            checker.push(
                arm_span,
                format!("integer pattern `{n}` does not match scrutinee of type `{other}`"),
                None,
            );
        }
        None => {}
    }
}

// @sace-calls choice_instance
fn check_exhaustiveness(
    checker: &mut FnChecker<'_>,
    scr_ty: Option<&TypeExpr>,
    covered_variants: &BTreeSet<String>,
    covered_true: bool,
    covered_false: bool,
    has_wildcard: bool,
    span: Span,
) -> bool {
    let instance = scr_ty.and_then(|t| checker.table.choice_instance(t));
    if has_wildcard {
        match scr_ty {
            Some(_) if instance.is_some() => {
                for v in instance.iter().flat_map(|(_, variants)| variants) {
                    if !covered_variants.contains(&v.name)
                        && v.fields.iter().any(|f| checker.table.is_must_type(&f.ty))
                    {
                        checker.push(span, format!("wildcard `else` arm discards linear `must` payload of variant `{}`", v.name), None);
                    }
                }
            }
            Some(TypeExpr::Generic { name, args }) if name == "Option" && args.len() == 1 => {
                if !covered_variants.contains("Some") && checker.table.is_must_type(&args[0]) {
                    checker.push(span, "wildcard `else` arm discards linear `must` payload of `Some`", None);
                }
            }
            Some(TypeExpr::Generic { name, args }) if name == "Result" && args.len() == 2 => {
                for (vname, fty) in [("Ok", &args[0]), ("Err", &args[1])] {
                    if !covered_variants.contains(vname) && checker.table.is_must_type(fty) {
                        checker.push(span, format!("wildcard `else` arm discards linear `must` payload of `{vname}`"), None);
                    }
                }
            }
            Some(other) if checker.table.is_must_type(other) => {
                checker.push(
                    span,
                    format!("wildcard `else` arm discards linear `must` value of type `{other}`"),
                    None,
                );
            }
            _ => {}
        }
        return true;
    }
    match scr_ty {
        Some(_) if instance.is_some() => {
            let Some((cname, variants)) = instance else {
                return false;
            };
            let mut complete = true;
            for v in &variants {
                if !covered_variants.contains(&v.name) {
                    complete = false;
                    checker.push(
                        span,
                        format!("non-exhaustive `match` on `{cname}`: missing variant `{}`", v.name),
                        Some(format!("add arm `case {}`", v.name)),
                    );
                }
            }
            complete
        }
        Some(TypeExpr::Generic { name, args })
            if (name == "Option" && args.len() == 1) || (name == "Result" && args.len() == 2) =>
        {
            let required: &[&str] = if name == "Option" { &["Some", "None"] } else { &["Ok", "Err"] };
            let mut complete = true;
            for req in required {
                if !covered_variants.contains(*req) {
                    complete = false;
                    checker.push(
                        span,
                        format!("non-exhaustive `match` on `{name}`: missing variant `{req}`"),
                        Some(format!("add arm `case {req}`")),
                    );
                }
            }
            complete
        }
        Some(TypeExpr::Named(n)) if n == "Bool" => {
            if covered_true && covered_false {
                true
            } else {
                checker.push(
                    span,
                    "non-exhaustive `match` on `Bool`: missing `true`/`false` or `else` arm",
                    Some("cover both `case true` and `case false`, or add an `else` arm".to_string()),
                );
                false
            }
        }
        Some(other) => {
            checker.push(
                span,
                format!("non-exhaustive `match` on `{other}`: missing wildcard `else` arm"),
                Some("add an `else` arm to cover remaining values".to_string()),
            );
            false
        }
        None => false,
    }
}

/// P2-18b: an arm after the wildcard `else` arm, or one repeating an earlier literal or variant
/// pattern, can never run; it is reported instead of silently ignored.
fn report_unreachable_arm(checker: &mut FnChecker<'_>, scr_ty: Option<&TypeExpr>, arm: &MatchArm, after_wildcard: bool, seen: &mut BTreeSet<String>) {
    if after_wildcard {
        checker.push(arm.span, "unreachable `match` arm: it follows the wildcard `else` arm, which matches every value", Some("move this arm before the `else` arm, or remove it".to_string()));
        return;
    }
    if arm.guard.is_some() { return; }
    let key = match &arm.pattern {
        Pattern::Wildcard | Pattern::Binding(_) | Pattern::Record { .. } | Pattern::Or(_) | Pattern::Range { .. } => return,
        Pattern::Variant { name, patterns } if Pattern::flat_variant_bindings(patterns).is_none() => return,
        Pattern::Variant { name, .. } => scr_ty
            .and_then(|ty| checker.table.choice_instance(ty))
            .and_then(|(owner, variants)| variants.into_iter().find(|v| crate::ast::matches_variant(&owner, &v.name, name)))
            .map_or_else(|| name.clone(), |v| v.name),
        Pattern::Int(n) => n.to_string(),
        Pattern::UInt128(n) => n.to_string(),
        Pattern::Bool(b) => b.to_string(),
        Pattern::Str(s) => format!("str:{s}"),
    };
    if !seen.insert(key.clone()) {
        checker.push(arm.span, format!("duplicate `match` arm `case {key}`: an earlier arm already matches it, so this one never runs"), Some("remove the duplicate arm".to_string()));
    }
}

// @sace-calls check_branch_body, matches_variant
pub fn check_match_stmt(
    checker: &mut FnChecker<'_>,
    scrutinee: &Expr,
    arms: &[MatchArm],
    span: Span,
    mut values: Option<&mut BranchValues>,
) -> bool {
    let scr_ty = match scrutinee {
        Expr::Var(vname, vspan) => {
            let is_linear = checker.locals.get(vname).is_some_and(|b| b.is_must);
            let ty = checker.check_var(vname, *vspan, is_linear, None);
            if is_linear && let Some(id) = checker.locals.get(vname).map(|b| b.id) {
                checker.mark_must_moved(vname, id, *vspan);
            }
            ty
        }
        // @sace-calls check_expr_for_sink
        _ => checker.check_expr_for_sink(scrutinee, None),
    };
    // Only the (unconditional) scrutinee may mark the whole `match` as diverging.
    let scrutinee_diverged = std::mem::take(&mut checker.diverged_expr);
    let before = checker.scope_state();
    let mut covered_variants = BTreeSet::new();
    let mut covered_true = false;
    let mut covered_false = false;
    let mut has_wildcard = false;
    let mut non_returning_arms: Vec<BTreeSet<u64>> = Vec::new();
    let mut seen_patterns = BTreeSet::new();

    for arm in arms {
        checker.restore_scope_state(before.clone());
        let first_binding = checker.next_binding_id;
        // @sace-calls report_unreachable_arm
        report_unreachable_arm(checker, scr_ty.as_ref(), arm, has_wildcard, &mut seen_patterns);
        let unguarded = arm.guard.is_none();
        match &arm.pattern {
            Pattern::Wildcard => if unguarded { has_wildcard = true; },
            Pattern::Binding(name) => {
                if let Some(ty) = scr_ty.as_ref() { bind_pattern_fields(checker, name, std::slice::from_ref(ty), std::slice::from_ref(name), arm.span); }
                if unguarded { has_wildcard = true; }
            }
            Pattern::Variant { name, patterns } => {
                let resolved = scr_ty.as_ref().and_then(|ty| checker.table.choice_instance(ty))
                    .and_then(|(owner, variants)| variants.into_iter().find(|v| crate::ast::matches_variant(&owner, &v.name, name)));
                let name = resolved.as_ref().map_or(name, |v| &v.name);
                if let Some(bindings) = Pattern::flat_variant_bindings(patterns) {
                    if unguarded { covered_variants.insert(name.clone()); }
                    check_variant_pattern(checker, scr_ty.as_ref(), name, &bindings, arm.span);
                }
            }
            Pattern::Int(n) => check_int_pattern(checker, scr_ty.as_ref(), (*n).into(), arm.span),
            Pattern::UInt128(n) => check_int_pattern(checker, scr_ty.as_ref(), (*n).into(), arm.span),
            Pattern::Range { start, end, .. } => { check_int_pattern(checker, scr_ty.as_ref(), (*start).into(), arm.span); check_int_pattern(checker, scr_ty.as_ref(), (*end).into(), arm.span); }
            Pattern::Str(_) => if let Some(other) = scr_ty.as_ref() && *other != TypeExpr::named("String") { checker.push(arm.span, format!("string pattern does not match scrutinee of type `{other}`"), None); },
            Pattern::Record { .. } | Pattern::Or(_) => {}
            Pattern::Bool(b) => {
                if let Some(other) = scr_ty.as_ref() && *other != TypeExpr::named("Bool") { checker.push(arm.span, format!("boolean pattern `{b}` does not match scrutinee of type `{other}`"), None); }
                if unguarded { if *b { covered_true = true; } else { covered_false = true; } }
            }
        }
        if let Some(guard) = &arm.guard && let Some(other) = checker.check_expr(guard) && other != TypeExpr::named("Bool") {
            checker.push(guard.span(), format!("match guard must be `Bool`, got `{other}`"), None);
        }
        // @sace-calls note_pattern_handles
        checker.note_pattern_handles(first_binding, scrutinee);
        // @sace-calls note_pattern_closures
        checker.note_pattern_closures(first_binding, scrutinee);
        if !check_branch_body(checker, &arm.body, arm.span, values.as_deref_mut()) {
            check_block_local_must_leaks(checker, &before, arm.span);
            non_returning_arms.push(checker.moved_ids.clone());
        }
    }

    let exhaustive = check_exhaustiveness(
        checker,
        scr_ty.as_ref(),
        &covered_variants,
        covered_true,
        covered_false,
        has_wildcard,
        span,
    );
    checker.diverged_expr = scrutinee_diverged;
    if exhaustive && !arms.is_empty() && non_returning_arms.is_empty() {
        checker.deferred_must_ids = before.deferred_ids;
        return true;
    }

    if !exhaustive {
        non_returning_arms.push(before.moved_ids.clone());
    }
    checker.restore_scope_state(before.clone());
    if !non_returning_arms.is_empty() {
        for (name, orig) in &before.locals {
            let any_moved = non_returning_arms.iter().any(|m| m.contains(&orig.id));
            let all_moved = non_returning_arms.iter().all(|m| m.contains(&orig.id));
            if orig.is_must && any_moved != all_moved {
                checker.push(
                    span,
                    format!("linear `must` value `{name}` is consumed on only some arms of `match`"),
                    Some(super::hints::one_branch_hint(name, "match")),
                );
            }
            if any_moved {
                checker.moved_ids.insert(orig.id);
            }
        }
    }
    false
}
