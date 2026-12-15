//! Verification of `Own` boxes, typed runtime containers, and borrowed `Slice` / `StrSlice`
//! views: well-formed types, element / key restrictions, and the typing of `own` / `unbox` /
//! deep clones / view operations.
//!
//! Container slots follow the `SAL-7` contract in [`super::container_layout`]: one-word
//! scalars and handles, plus multi-word `Int128` / `UInt128`, records, choices and arrays whose
//! leaves are storable. `SAL-MIR` *fails closed* on frame-scoped `Decimal` handles, `Own` boxes
//! (which would escape scope-based drops), views, and `Bytes` / `Pool` / opaque handles inside a
//! multi-word value. Map keys and set elements compare canonical words, so every leaf must be an
//! integer or `Bool`: a `String` or `Float` key would compare by handle / bit pattern and
//! diverge from the interpreter.
//!
//! `Own<T>` boxes are word-copied, cloned and freed by the native box runtime, so `T` may not
//! hold (at any depth) a container, `Bytes`, an opaque handle, a view or a `Decimal`.
//!
//! An `asSlice` view of an inline array borrows the array's storage, so (defense in depth
//! behind the checker) the array must be a named local place (never an rvalue or compiler
//! temporary) and the view may not be stored into a local, or returned, beyond that local's scope.

use super::refs::expr_children;
use super::container_layout::elem_slot_layout;
use super::verify::{FnCtx, verify_type, verr};
use super::verify_expr::verify_expr;
use super::{MirError, MirExpr, MirExprKind, MirModule, MirType, ViewOp};
use sal_core::builtins::slot_rules::slot_is_key;
use sal_core::builtins::{ContainerFamily, types};

/// Why `ty` cannot fill a container slot, or (`key`) be a map key / set element: the `SAL-7`
/// contract of [`elem_slot_layout`] and its `can_be_map_key` (`None` if it can).
pub(super) fn slot_problem(module: &MirModule, ty: &MirType, key: bool) -> Option<String> {
    match elem_slot_layout(module, ty) {
        Err(why) => Some(why),
        Ok(layout) if key && !layout.can_be_map_key => Some(format!(
            "map keys and set elements must be integers, `Bool`, or records / choices / arrays of only integers and `Bool` (the runtime compares canonical words, so {ty:?} would compare by handle or bit pattern)"
        )),
        Ok(_) => None,
    }
}

/// Why a value of `ty` cannot live inside an `Own` box (`None` if it can): containers, byte
/// buffers, opaque handles, views and frame-scoped `Decimal128` handles, at any depth of nested
/// records, choices, arrays and boxes. The box runtime copies, clones and frees words, so such
/// a payload would alias or leak its runtime object. Every `Own<T>` in record / choice fields,
/// signatures, locals and expressions reaches this check through [`verify_special_type`], so
/// every backend fails closed.
fn unboxable<'m>(module: &'m MirModule, ty: &'m MirType, seen: &mut Vec<&'m str>) -> Option<&'static str> {
    match ty {
        MirType::Decimal => Some("Decimal"),
        MirType::Bytes => Some("Bytes"),
        MirType::Handle => Some("runtime handle"),
        MirType::StrSlice | MirType::Slice(_) => Some("borrowed view"),
        MirType::Container(fam, _) if fam != "Id" => Some("container"),
        MirType::Own(inner) | MirType::Array(inner, _) => unboxable(module, inner, seen),
        MirType::Record(n) | MirType::Choice(n) if seen.contains(&n.as_str()) => None,
        MirType::Record(n) => {
            seen.push(n);
            let found = module.records.get(n).into_iter().flat_map(|r| &r.fields).find_map(|f| unboxable(module, &f.ty, seen));
            seen.pop();
            found
        }
        MirType::Choice(n) => {
            seen.push(n);
            let mut fields = module.choices.get(n).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
            let found = fields.find_map(|f| unboxable(module, &f.ty, seen));
            seen.pop();
            found
        }
        _ => None,
    }
}

// @sace-calls slot_problem
// @sace-calls verr
// @sace-calls verify_type
// @sace-calls unboxable
/// Well-formedness of `Own<T>`, `Slice<T>`, `StrSlice` and typed container types.
// @sace-calls contains_decimal
pub(super) fn verify_special_type(module: &MirModule, ty: &MirType, scope: &str) -> Result<(), MirError> {
    match ty {
        MirType::Own(inner) => {
            verify_type(module, inner, scope)?;
            if module.contains_decimal(inner) || module.holds_view(inner) {
                return Err(verr(scope, format!("`Own<{inner:?}>`: a `Decimal` value or borrowed view cannot be boxed")));
            }
            if let Some(what) = unboxable(module, inner, &mut Vec::new()) {
                return Err(verr(scope, format!("`Own<{inner:?}>`: a {what} cannot be boxed by the native runtime yet")));
            }
            Ok(())
        }
        MirType::Slice(elem) => {
            verify_type(module, elem, scope)?;
            if module.holds_view(elem) {
                return Err(verr(scope, format!("`Slice` of views {elem:?} is unsupported")));
            }
            Ok(())
        }
        MirType::Container(family, args) => {
            for a in args {
                verify_type(module, a, scope)?;
            }
            let shape = ContainerFamily::from_name(family).filter(|_| types::generic_arity(family) == Some(Some(args.len())));
            let problem = match shape {
                Some(f) => args.iter().enumerate().find_map(|(i, a)| slot_problem(module, a, slot_is_key(f, i) == Some(true))),
                None => Some(format!("malformed container type `{family}` with {} type argument(s)", args.len())),
            };
            match problem {
                Some(p) => Err(verr(scope, format!("`{family}<{args:?}>`: {p}"))),
                None => Ok(()),
            }
        }
        _ => Ok(()),
    }
}

// @sace-calls verify_expr
// @sace-calls verr
// @sace-calls sliced_array
// @sace-calls place_root
// @sace-calls verify_special_type
/// `OwnNew` (`Own(T)` of a `T` operand), `Unbox` (`T` of an `Own(T)` operand), `DeepClone`
/// (same owning type) and `View` (operand types per [`super::ViewOp::result_type`]).
pub(super) fn verify_own_expr(ctx: &FnCtx<'_>, expr: &MirExpr) -> Result<(), MirError> {
    let scope = &ctx.func.name;
    match &expr.kind {
        MirExprKind::OwnNew(inner) => {
            verify_expr(ctx, inner)?;
            if expr.ty != MirType::Own(Box::new(inner.ty.clone())) {
                return Err(verr(scope, format!("`own` of {:?} annotated as {:?}", inner.ty, expr.ty)));
            }
            verify_special_type(ctx.module, &expr.ty, scope)?;
        }
        MirExprKind::Unbox { boxed, .. } => {
            verify_expr(ctx, boxed)?;
            if boxed.ty != MirType::Own(Box::new(expr.ty.clone())) {
                return Err(verr(scope, format!("`unbox` of {:?} annotated as {:?}", boxed.ty, expr.ty)));
            }
        }
        MirExprKind::DeepClone(inner) => {
            verify_expr(ctx, inner)?;
            if inner.ty != expr.ty || !ctx.module.needs_drop(&expr.ty) {
                return Err(verr(scope, format!("deep clone of {:?} annotated as {:?}", inner.ty, expr.ty)));
            }
        }
        MirExprKind::View { op, args } => {
            for a in args {
                verify_expr(ctx, a)?;
            }
            if let Some(src) = sliced_array(*op, args)
                && place_root(src).is_none_or(|root| root.starts_with('$') && !root.starts_with("$view_array"))
            {
                return Err(verr(scope, "`asSlice` of an array must borrow a named local place, not a temporary its view could outlive"));
            }
            let tys: Vec<MirType> = args.iter().map(|a| a.ty.clone()).collect();
            if op.result_type(&tys).is_none_or(|ty| ty != expr.ty) {
                return Err(verr(scope, format!("view `{op:?}` over {tys:?} annotated as {:?}", expr.ty)));
            }
        }
        _ => {}
    }
    Ok(())
}

/// The array operand of an `asSlice` view over an inline array.
fn sliced_array(op: ViewOp, args: &[MirExpr]) -> Option<&MirExpr> {
    match (op, args) {
        (ViewOp::AsSlice, [src]) if matches!(src.ty, MirType::Array(..)) => Some(src),
        _ => None,
    }
}

/// Root local of a place path `x`, `x.a.b` (`None` for any other expression).
fn place_root(e: &MirExpr) -> Option<&str> {
    match &e.kind {
        MirExprKind::Local(name) => Some(name),
        MirExprKind::Field { base, .. } => place_root(base),
        _ => None,
    }
}

// @sace-calls sliced_array
// @sace-calls place_root
// @sace-calls expr_children
/// Root locals of every array borrowed by an `asSlice` inside `e`.
fn sliced_roots<'e>(e: &'e MirExpr, out: &mut Vec<&'e str>) {
    if let MirExprKind::View { op, args } = &e.kind
        && let Some(root) = sliced_array(*op, args).and_then(place_root)
    {
        out.push(root);
    }
    for child in expr_children(e) {
        sliced_roots(child, out);
    }
}

// @sace-calls sliced_roots
// @sace-calls verr
/// A view-holding value stored into local `target` (or returned, `target = None`) must not
/// outlive an array it slices: each root must be declared no deeper than `target` (a parameter
/// when returned).
pub(super) fn verify_view_escape(ctx: &FnCtx<'_>, target: Option<&str>, value: &MirExpr) -> Result<(), MirError> {
    if !ctx.module.holds_view(&value.ty) {
        return Ok(());
    }
    let depth = |name: &str| ctx.scopes.iter().rposition(|s| s.contains_key(name));
    let limit = match target {
        Some(local) => depth(local),
        None => Some(0),
    };
    let mut roots = Vec::new();
    sliced_roots(value, &mut roots);
    for root in roots {
        if let (Some(have), Some(limit)) = (depth(root), limit)
            && have > limit
        {
            return Err(verr(&ctx.func.name, format!("a view of array `{root}` outlives its storage")));
        }
    }
    Ok(())
}
