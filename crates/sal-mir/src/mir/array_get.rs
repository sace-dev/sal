//! `arrayGet(array, index)` lowering and the write-set query that lets it skip a copy.
//!
//! Operands evaluate left to right, so an effectful index (MVS lets `arrayGet(a, bump(edit a))`
//! through) must not change the array value already read: the array is snapshotted into a `$t`
//! temporary before the index runs. That snapshot is a full copy of the array (18 KiB for an
//! `Array<Array<Int, 32>, 72>` parameter, all of `a` for a self-indexing `arrayGet(a,
//! arrayGet(b, i))`), and it is pure overhead when the array is a plain local path (`a`,
//! `s.rows`) of non-owning data whose root local nothing the index lowers to can write:
//! reading such a path has no effect and cannot trap, so reading it after the index observes
//! exactly the bytes it held before. Every backend then indexes the place in situ (LLVM: one
//! `getelementptr` chain into the backing storage, no stack temporary, no `memcpy`).
//!
//! A local is written only by an `Assign` / `ArraySet` / `Drop` of a place rooted at it, a
//! rebinding `Let` / `for` variable / `match` binding of its name, or a call that passes a place
//! rooted at it (`edit` / `take` arguments, including the captures of a known closure, which
//! defunctionalization passes as places). [`expr_writes`] / [`stmts_write`] look for exactly
//! those, through every nested expression and statement body.

use super::intrinsics::trivially_pure;
use super::lower::FnLower;
use super::refs::{expr_children, stmt_parts};
use super::{MirArg, MirError, MirExpr, MirExprKind, MirPattern, MirStmt, MirType};
use sal_core::ast::CallArg;

/// Root local of a plain local path (`x`, `x.a.b`); `None` for anything that evaluates code.
pub(super) fn path_root(e: &MirExpr) -> Option<&str> {
    match &e.kind {
        MirExprKind::Local(name) => Some(name),
        MirExprKind::Field { base, .. } => path_root(base),
        _ => None,
    }
}

/// `true` if evaluating `e` may write local `root` (a call passing a place rooted at it).
pub(super) fn expr_writes(e: &MirExpr, root: &str) -> bool {
    let direct = match &e.kind {
        MirExprKind::Call { args, .. } => args.iter().any(|a| matches!(a, MirArg::Place(p) if p.local == root)),
        _ => false,
    };
    direct || expr_children(e).into_iter().any(|c| expr_writes(c, root))
}

/// `true` if running `stmts` may write (or rebind) local `root`.
// @sace-calls stmt_writes
pub(super) fn stmts_write(stmts: &[MirStmt], root: &str) -> bool {
    stmts.iter().any(|s| stmt_writes(s, root))
}

// @sace-calls expr_writes
// @sace-calls stmts_write
fn stmt_writes(stmt: &MirStmt, root: &str) -> bool {
    let direct = match stmt {
        MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => name == root,
        MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => place.local == root,
        MirStmt::Match { arms, .. } => arms.iter().any(|arm| match &arm.pattern {
            MirPattern::Variant { bindings, .. } => bindings.iter().any(|b| b.local == root),
            _ => false,
        }),
        _ => false,
    };
    let (exprs, bodies) = stmt_parts(stmt);
    direct || exprs.into_iter().any(|e| expr_writes(e, root)) || bodies.into_iter().any(|b| stmts_write(b, root))
}

impl FnLower<'_, '_> {
    // @sace-calls path_root
    // @sace-calls expr_writes
    // @sace-calls stmts_write
    /// `array` may be read after the index lowered from `mark` on: a non-owning plain local
    /// path whose root neither the index expression nor its preamble writes.
    fn array_survives_index(&self, array: &MirExpr, index: &MirExpr, mark: usize) -> bool {
        let Some(root) = path_root(array) else { return false };
        let preamble = self.pre.get(mark..).unwrap_or_default();
        !self.owning(&array.ty) && !expr_writes(index, root) && !stmts_write(preamble, root)
    }

    // @sace-calls trivially_pure
    // @sace-calls array_survives_index
    // @sace-calls spill_at
    // @sace-calls spill_stmt
    /// `arrayGet(a, i)`: the array, then the index, then (in the backend) the bounds check and
    /// read. The array is snapshotted ahead of an effectful index or the index's preamble
    /// unless [`Self::array_survives_index`] proves the copy unobservable.
    pub(super) fn lower_array_get(&mut self, a: &CallArg, i: &CallArg) -> Result<MirExpr, MirError> {
        let arr = self.lower_expr(&a.expr, None)?;
        let arr = self.read_value(arr);
        let MirType::Array(elem, _) = arr.ty.clone() else {
            return self.err(format!("`arrayGet` expects an Array, got {:?}", arr.ty));
        };
        let mark = self.pre.len();
        let index = self.lower_index(&i.expr)?;
        let arr = if self.array_survives_index(&arr, &index, mark) {
            arr
        } else if trivially_pure(&i.expr) || matches!(&arr.kind, MirExprKind::Local(n) if n.starts_with('$')) {
            self.spill_at(mark, arr)
        } else {
            let name = self.fresh("$t");
            let ty = arr.ty.clone();
            let stmt = self.spill_stmt(&name, arr);
            self.pre.insert(mark, stmt);
            MirExpr::new(ty, MirExprKind::Local(name))
        };
        Ok(MirExpr::new(*elem, MirExprKind::ArrayGet { array: Box::new(arr), index: Box::new(index) }))
    }

    /// Portable, checked read-modify-write. Each frozen index is evaluated once
    /// and its ArrayGet traps before the next index. LLVM can fold these single-use
    /// row temporaries into the backing address. Other targets use plain MIR.
    pub(super) fn array_destination(&mut self, expr: &sal_core::Expr) -> Result<(super::MirPlace, Vec<MirStmt>), MirError> {
        use sal_core::ast::ArrayProjection;
        let (base, path) = expr.array_place();
        let mut place = self.lower_place(base)?;
        let mut read = MirExpr::new(place.ty.clone(), MirExprKind::Local(place.local.clone()));
        let mut stores = Vec::new();
        for step in path {
            match step {
                ArrayProjection::Field(field) => {
                    let Some(f) = self.m.tys.record_field(&place.ty, field) else {
                        return self.err(format!("unknown array field `.{field}`"));
                    };
                    place.ty = f.ty.clone();
                    place.fields.push(field.to_owned());
                    read = MirExpr::new(place.ty.clone(), MirExprKind::Field { base: Box::new(read), field: field.to_owned() });
                }
                ArrayProjection::Index(arg) => {
                    let MirType::Array(elem, _) = place.ty.clone() else { return self.err("expected array projection") };
                    if self.owning(&elem) {
                        return self.err("cannot project an owning array element for edit");
                    }
                    let idx = self.lower_index(&arg.expr)?;
                    let index = self.spill_value(idx);
                    let name = self.fresh("$row");
                    let value = MirExpr::new(*elem.clone(), MirExprKind::ArrayGet { array: Box::new(read), index: Box::new(index.clone()) });
                    self.pre.push(MirStmt::Let { name: name.clone(), ty: *elem.clone(), value });
                    read = MirExpr::new(*elem.clone(), MirExprKind::Local(name.clone()));
                    stores.push(MirStmt::ArraySet { place, index, value: read.clone() });
                    place = super::MirPlace { local: name, ty: *elem, fields: Vec::new() };
                }
            }
        }
        Ok((place, stores))
    }
}
