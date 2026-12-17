//! WGSL literal narrowing over `SAL-MIR`, run before the WGSL front checks: `SAL-MIR` types an
//! untyped integer literal `Int64` and an untyped float literal `Float64`, which WGSL defaults
//! to `i32` (`u32` above `i32::MAX`) and `f32`. Narrowing runs bottom-up, so an operator,
//! array literal, or element read built only from narrowed literals is retyped too, and so are
//! the compiler temporaries (`let $t = 2 + 2` from `assertEq`) and literal `for` ranges they
//! initialize, together with every later read of those locals. Anything that mixes a narrowed
//! literal with a real 64-bit value keeps its 64-bit type, so the gate still rejects it.

use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt, MirType};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// `Int64` / `Float64`: the types `SAL-MIR` gives untyped literals.
fn wgsl_is_wide(ty: &MirType) -> bool {
    matches!(ty, MirType::Int(IntWidth::Int64) | MirType::Float64)
}

/// Retypes the integer literal `lit` to `ty` when its value fits.
fn wgsl_retype_lit(lit: &mut MirExpr, ty: &MirType) -> bool {
    match (&lit.kind, ty) {
        (MirExprKind::Int(n), MirType::Int(w)) if w.in_range(*n) => {
            lit.ty = ty.clone();
            true
        }
        _ => false,
    }
}

/// Retypes an integer literal operand to its sibling's type when the two disagree and the
/// value fits (`2 + 3000000000`: both `u32`; a narrowed literal next to a real `Int64` returns
/// to `Int64`).
// @sace-calls wgsl_retype_lit
fn wgsl_unify(a: &mut MirExpr, b: &mut MirExpr) {
    if a.ty != b.ty && !wgsl_retype_lit(a, &b.ty) {
        wgsl_retype_lit(b, &a.ty);
    }
}

/// Narrows `e` bottom-up (`temps`: narrowed locals and their 32-bit types); `true` when `e`
/// itself went from a 64-bit to a 32-bit type.
// @sace-calls wgsl_is_wide
// @sace-calls wgsl_unify
fn wgsl_narrow_expr(e: &mut MirExpr, temps: &BTreeMap<String, MirType>) -> bool {
    let wide = wgsl_is_wide(&e.ty);
    let new_ty = match &mut e.kind {
        MirExprKind::Int(n) if wide => [IntWidth::Int32, IntWidth::UInt32].into_iter().find(|w| w.in_range(*n)).map(MirType::Int),
        MirExprKind::Float(_) if wide => Some(MirType::Float32),
        MirExprKind::Local(name) if wide => temps.get(name.as_str()).cloned(),
        MirExprKind::Unary { operand, .. } => (wgsl_narrow_expr(operand, temps) && wide).then(|| operand.ty.clone()),
        MirExprKind::Binary { op, lhs, rhs } => {
            let (l, r) = (wgsl_narrow_expr(lhs, temps), wgsl_narrow_expr(rhs, temps));
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                (wide && l).then(|| lhs.ty.clone())
            } else {
                wgsl_unify(lhs, rhs);
                (wide && (l || r) && lhs.ty == rhs.ty && !wgsl_is_wide(&lhs.ty)).then(|| lhs.ty.clone())
            }
        }
        MirExprKind::Wrapping { lhs, rhs, .. } => {
            let (l, r) = (wgsl_narrow_expr(lhs, temps), wgsl_narrow_expr(rhs, temps));
            wgsl_unify(lhs, rhs);
            (wide && (l || r) && lhs.ty == rhs.ty && !wgsl_is_wide(&lhs.ty)).then(|| lhs.ty.clone())
        }
        MirExprKind::Rotate { value, count, .. } => {
            let narrowed = wgsl_narrow_expr(value, temps);
            wgsl_narrow_expr(count, temps);
            (wide && narrowed).then(|| value.ty.clone())
        }
        MirExprKind::ArrayLit(items) => {
            let all = items.iter_mut().map(|item| wgsl_narrow_expr(item, temps)).fold(true, |acc, n| acc & n);
            match (&e.ty, items.first()) {
                (MirType::Array(elem, len), Some(first)) if all && wgsl_is_wide(elem) && items.iter().all(|i| i.ty == first.ty) => Some(MirType::Array(Box::new(first.ty.clone()), *len)),
                _ => None,
            }
        }
        MirExprKind::ArrayGet { array, index } => {
            wgsl_narrow_expr(index, temps);
            match (wgsl_narrow_expr(array, temps), &array.ty) {
                (true, MirType::Array(elem, _)) if wide => Some((**elem).clone()),
                _ => None,
            }
        }
        // A 64-bit operand keeps its `Int64` result (rejected later): narrowing would drop the
        // bit pattern seen by width-sensitive counts.
        MirExprKind::BitCount(_, x) => (!wgsl_is_wide(&x.ty) && { wgsl_narrow_expr(x, temps); wide }).then_some(MirType::Int(IntWidth::Int32)),
        MirExprKind::Field { base: x, .. } | MirExprKind::Cast(x) => {
            wgsl_narrow_expr(x, temps);
            None
        }
        MirExprKind::Call { args, .. } => {
            args.iter_mut().for_each(|a| if let MirArg::Value(v) = a { wgsl_narrow_expr(v, temps); });
            None
        }
        MirExprKind::Record { fields, .. } => {
            fields.iter_mut().for_each(|(_, v)| { wgsl_narrow_expr(v, temps); });
            None
        }
        MirExprKind::FloatMath { args, .. } => {
            args.iter_mut().for_each(|a| { wgsl_narrow_expr(a, temps); });
            None
        }
        _ => None,
    };
    let Some(ty) = new_ty else { return false };
    e.ty = ty;
    true
}

/// Narrows every statement of `body`, recording narrowed `$` temporaries and literal `for`
/// variables in `temps` before their later reads.
// @sace-calls wgsl_narrow_expr
// @sace-calls wgsl_unify
// @sace-calls wgsl_is_wide
fn wgsl_narrow_block(body: &mut [MirStmt], temps: &mut BTreeMap<String, MirType>) {
    for stmt in body {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                if wgsl_narrow_expr(value, temps) && name.starts_with('$') && wgsl_is_wide(ty) {
                    *ty = value.ty.clone();
                    temps.insert(name.clone(), ty.clone());
                }
            }
            MirStmt::Assign { place, value } => {
                wgsl_narrow_expr(value, temps);
                if let (true, Some(ty)) = (place.fields.is_empty(), temps.get(&place.local)) {
                    place.ty = ty.clone();
                    let mut slot = MirExpr::new(ty.clone(), MirExprKind::Zero);
                    wgsl_unify(value, &mut slot);
                }
            }
            MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => {
                wgsl_narrow_expr(e, temps);
            }
            MirStmt::If { cond, then_body, else_body } => {
                wgsl_narrow_expr(cond, temps);
                wgsl_narrow_block(then_body, temps);
                wgsl_narrow_block(else_body, temps);
            }
            MirStmt::While { cond, body } => {
                wgsl_narrow_expr(cond, temps);
                wgsl_narrow_block(body, temps);
            }
            MirStmt::ArraySet { index, value, .. } => {
                wgsl_narrow_expr(index, temps);
                wgsl_narrow_expr(value, temps);
            }
            MirStmt::ForRange { var, ty, start, end, body } => {
                let (s, e) = (wgsl_narrow_expr(start, temps), wgsl_narrow_expr(end, temps));
                wgsl_unify(start, end);
                if s && e && wgsl_is_wide(ty) && start.ty == end.ty {
                    *ty = start.ty.clone();
                    temps.insert(var.clone(), ty.clone());
                }
                wgsl_narrow_block(body, temps);
            }
            _ => {}
        }
    }
}

/// Narrow every untyped literal of `mir` (array indices, `arrayLength`, `assertEq`, ranges).
// @sace-calls wgsl_narrow_block
pub(super) fn wgsl_narrow_literals(mir: &mut MirModule) {
    mir.functions.iter_mut().for_each(|f| wgsl_narrow_block(&mut f.body, &mut BTreeMap::new()));
}
