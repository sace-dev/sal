//! Fixed-size array literals, index typing and `arraySet`.

use super::FnChecker;
use super::alias::record_copy_out_call;
use crate::ast::{CallArg, Expr, ParamMode, Span, TypeExpr};

/// Index types accepted by `arrayGet` / `arraySet`.
const INDEX_TYPES: [&str; 3] = ["Int", "Int32", "UInt32"];

/// Types `[e0, e1, ...]` (or `[value; count]`, `repeat = Some(count)`) as `Array<T, N>`,
/// using an expected `Array<T, N>` for the elements.
// @sace-calls check_repeat_elem
// @sace-calls check_own_copy
// @sace-calls check_refined_const_expr
pub(super) fn check_array_lit(
    checker: &mut FnChecker<'_>,
    elements: &[Expr],
    span: Span,
    repeat: Option<usize>,
    expected: Option<&TypeExpr>,
) -> Option<TypeExpr> {
    let (hint, expected_size) = match expected {
        Some(TypeExpr::Array { elem, size }) => (Some(elem.as_ref().clone()), Some(*size)),
        _ => (None, None),
    };
    let hinted = hint.is_some();
    let mut elem_ty = hint;
    let mut ok = true;
    for element in elements {
        // Elements move into the array like record / choice constructor fields, so a fresh
        // linear rvalue (`[function() returns Unit do consume(take t) end]`) is consumed here.
        // @sace-calls check_expr_for_sink
        let Some(ty) = checker.check_expr_for_sink(element, elem_ty.as_ref()) else {
            ok = false;
            continue;
        };
        // `SAL-MIR` deep-clones an `Own`-holding place stored as an element (P1-A2).
        checker.check_own_copy(element, &ty, element.span(), false);
        // An expected element type only admits assignable elements; otherwise the elements
        // join to their widest common type (`Fn` and `FnOnce`, or narrower effects).
        // @sace-calls type_assignable
        // @sace-calls type_join
        let joined = match &elem_ty {
            None => Some(ty.clone()),
            Some(want) if hinted => checker.table.type_assignable(&ty, want).then(|| want.clone()),
            Some(prev) => checker.table.type_join(prev, &ty),
        };
        match (joined, &elem_ty) {
            (Some(joined), _) => {
                super::refined::check_refined_const_expr(checker, element, &joined, element.span());
                elem_ty = Some(joined);
            }
            (None, Some(want)) => {
                checker.push(
                    element.span(),
                    format!("array literal element has type `{ty}`, expected `{want}`"),
                    None,
                );
                ok = false;
            }
            (None, None) => ok = false,
        }
    }
    let Some(elem) = elem_ty else {
        checker.push(span, "array literal needs at least one element (`Array` sizes are positive)", None);
        return None;
    };
    if !checker.table.type_may_escape(&elem) {
        checker.push(span, format!("array literal cannot hold borrowed view `{elem}` (it never escapes its owner)"), None);
        return None;
    }
    if repeat.is_some() && !check_repeat_elem(checker, &elem, span) {
        return None;
    }
    let len = repeat.unwrap_or(elements.len());
    if let Some(size) = expected_size
        && size != len
    {
        checker.push(span, format!("array literal has {len} element(s) but `Array<{elem}, {size}>` expects {size}"), None);
        return None;
    }
    ok.then(|| TypeExpr::Array { elem: Box::new(elem), size: len })
}

/// `[value; count]` copies one evaluated `value` into every slot, so its type must be plain
/// data: no heap handle (`String`, `Bytes`, containers, `Own`), no linear `must` value and no
/// closure (each would be aliased `count` times).
fn check_repeat_elem(checker: &mut FnChecker<'_>, elem: &TypeExpr, span: Span) -> bool {
    let table = checker.table;
    if table.holds_heap_handle(elem) || table.is_must_type(elem) || table.holds_fn(elem) {
        checker.push(
            span,
            format!("`[value; count]` cannot repeat `{elem}`: it owns storage a copy would alias"),
            Some("list the elements explicitly, or build the array with `arraySet` in a loop".to_string()),
        );
        return false;
    }
    true
}

/// Checks an `arrayGet` / `arraySet` index type: `Int` (`Int64`), `Int32` or `UInt32`.
/// Bounds are checked at run time (a deterministic trap).
pub(super) fn check_array_index(checker: &mut FnChecker<'_>, callee: &str, arg: &CallArg) {
    let int = TypeExpr::named("Int");
    if let Some(idx_ty) = checker.check_expr_expected(&arg.expr, Some(&int))
        && !INDEX_TYPES.iter().any(|t| checker.table.types_equal(&idx_ty, &TypeExpr::named(*t)))
    {
        checker.push(
            arg.span,
            format!("`{callee}` index expects `Int`, `Int32` or `UInt32`, got `{idx_ty}`"),
            None,
        );
    }
}

// `arraySet(edit array, index, value) -> Unit` updates one element in place.
// @sace-calls check_array_index
// @sace-calls check_refined_const_expr
pub(super) fn check_array_set(checker: &mut FnChecker<'_>, args: &[CallArg], span: Span) -> Option<TypeExpr> {
    let [array, index, value] = args else {
        checker.push(span, format!("`arraySet` expects 3 argument(s), got {}", args.len()), None);
        return None;
    };
    if array.mode != ParamMode::Edit {
        checker.push(array.span, "`arraySet` expects its array as an `edit` argument", Some("write `arraySet(edit xs, index, value)`".to_string()));
    }
    for arg in [index, value] {
        if arg.mode != ParamMode::Read {
            checker.push(arg.span, format!("`arraySet` index and value are `read` arguments, got `{}`", arg.mode), None);
        }
    }
    // @sace-calls check_not_borrowed
    let (base, path) = array.expr.array_place();
    if let Some(root) = base.root_var() {
        checker.check_not_borrowed(root, array.span, "mutate");
    }
    match base.root_var().map(|root| (root, checker.locals.get(root).map(|b| b.mutable))) {
        Some((_, Some(true))) => {}
        Some((root, Some(false))) => checker.push(
            array.span,
            format!("cannot pass immutable binding `{root}` as `edit`"),
            Some(format!("declare `{root}` as `var` or `edit`")),
        ),
        _ => checker.push(array.span, "`arraySet` array must be a mutable variable or field", None),
    }
    // Field-path MVS aliasing, as for user calls (`arraySet(edit s.arr, s.idx, s.val)` is
    // disjoint), except that the index and a plain-data value are copied out *before* the
    // store, so reading the edited array there is sequenced: `arraySet(edit s.c, i,
    // arrayGet(s.c, i) + 1)`. Nested `edit`s and handle-holding elements still alias.
    // @sace-calls record_copy_out_call
    // @sace-calls holds_heap_handle
    let arr_ty = checker.check_expr(&array.expr);
    let copy_out = matches!(&arr_ty, Some(TypeExpr::Array { elem, .. })
        if !checker.table.holds_heap_handle(elem) && !checker.table.is_must_type(elem) && !checker.table.holds_fn(elem));
    let mut operands: Vec<_> = path.iter().filter_map(|step| match step {
        crate::ast::ArrayProjection::Index(arg) => Some(*arg),
        crate::ast::ArrayProjection::Field(_) => None,
    }).collect();
    if operands.is_empty() {
        record_copy_out_call(checker, "arraySet", array, [index, value], copy_out);
    } else {
        // Reserve the entire indexed root, including while computing outer indices.
        let target = CallArg { expr: base.clone(), mode: ParamMode::Edit, name: None, span: array.span };
        if checker.probe_type(base).is_some_and(|ty| checker.table.is_must_type(&ty) || checker.table.holds_heap_handle(&ty) || checker.table.holds_fn(&ty)) {
            checker.push(array.span, "indexed arraySet requires a plain-data root", None);
        }
        operands.extend([index, value]);
        record_copy_out_call(checker, "arraySet", &target, operands, copy_out);
    }
    let arr_ty = arr_ty?;
    let TypeExpr::Array { elem, .. } = arr_ty else {
        checker.push(array.span, format!("`arraySet` expects fixed `Array<Item, size>`, got `{arr_ty}`"), None);
        return None;
    };
    check_array_index(checker, "arraySet", index);
    if checker.table.is_must_type(&elem) {
        checker.push(span, format!("`arraySet` cannot overwrite linear `must` elements of type `{elem}`"), None);
    }
    if let Some(val_ty) = checker.check_expr_expected(&value.expr, Some(&elem)) {
        if !checker.table.type_assignable(&val_ty, &elem) {
            checker.push(value.span, format!("`arraySet` value expects `{elem}`, got `{val_ty}`"), None);
        } else {
            super::refined::check_refined_const_expr(checker, &value.expr, &elem, value.span);
        }
    }
    Some(TypeExpr::unit())
}
