//! Inline `TRAP_CONTRACT` refinement guards emitted by `SAL-MIR` lowering at interior
//! refined bounded integer boundaries (`let`, assignment, explicit cast, record/choice
//! constructors) whenever the value is not statically proved to satisfy the predicate.

use super::lower::{FnLower, not};
use super::{MirError, MirExpr, MirExprKind, MirPlace, MirStmt, MirType, TRAP_CONTRACT};
use sal_core::ast::{Expr, TypeExpr};
use std::collections::BTreeMap;

impl FnLower<'_, '_> {
    /// Record that MIR local `mir_local` has refined alias type `decl_ty` and currently
    /// satisfies its invariant.
    pub(super) fn record_local_alias(&mut self, mir_local: &str, decl_ty: &TypeExpr) {
        if let Some(alias) = self.m.refined.alias_name(decl_ty) {
            self.local_aliases.insert(mir_local.to_string(), (alias.to_string(), true));
        }
    }

    /// Defensively marks a local's refined alias provenance as untrusted if it was passed
    /// by `edit` to a parameter with a different/wider type, so subsequent reads never elide
    /// refinement guards.
    pub(super) fn note_edit_place_alias(&mut self, place: &MirPlace, param_ty: &TypeExpr) {
        if !place.fields.is_empty() {
            return;
        }
        if let Some((alias, valid)) = self.local_aliases.get_mut(&place.local)
            && self.m.refined.alias_name(param_ty) != Some(alias.as_str())
        {
            *valid = false;
        }
    }

    /// Infers the refined alias type of `src_expr` when a `let`/`var` omits its annotation
    /// (e.g. `var x = validPort`, `var x = raw as Port`, `var x = makePort()`, `var x = c.port`).
    fn infer_expr_alias(&self, src_expr: &Expr) -> Option<TypeExpr> {
        match src_expr {
            Expr::Var(v, _) => {
                let (mir_local, _) = self.scopes.iter().rev().find_map(|s| s.get(v))?;
                let (alias, _) = self.local_aliases.get(mir_local)?;
                Some(TypeExpr::Named(alias.clone()))
            }
            Expr::Cast { ty, .. } => self.m.refined.alias_name(ty).map(|a| TypeExpr::Named(a.to_string())),
            Expr::Call { callee, .. } => {
                let sig = self.m.fns.get(callee.as_str()).map(|f| &f.sig).or_else(|| self.m.externs.get(callee.as_str()).copied())?;
                self.m.refined.alias_name(&sig.ret).map(|a| TypeExpr::Named(a.to_string()))
            }
            Expr::FieldAccess { base, field, .. } => {
                let Expr::Var(root, _) = base.as_ref() else { return None };
                let (_, MirType::Record(rec_name)) = self.scopes.iter().rev().find_map(|s| s.get(root))? else {
                    return None;
                };
                let decl = self.m.record_decls.get(rec_name)?;
                let f = decl.fields.iter().find(|f| f.name == *field)?;
                self.m.refined.alias_name(&f.ty).map(|a| TypeExpr::Named(a.to_string()))
            }
            _ => None,
        }
    }

    /// True when `src_expr` is statically known to satisfy `target_ty` (a valid compile-time
    /// integer constant, an already-guarded cast to the exact same alias, or a non-tainted
    /// variable tracked under the exact same alias).
    // @sace-calls const_satisfies_alias
    fn statically_refined(&self, src_expr: &Expr, target_ty: &TypeExpr) -> bool {
        if crate::refined::const_satisfies_alias(src_expr, target_ty, &self.m.refined) {
            return true;
        }
        let target_alias = self.m.refined.alias_name(target_ty);
        if let Expr::Cast { ty, .. } = src_expr
            && target_alias.is_some()
            && self.m.refined.alias_name(ty) == target_alias
        {
            return true;
        }
        if let Expr::Var(v, _) = src_expr
            && let Some((mir_local, _)) = self.scopes.iter().rev().find_map(|s| s.get(v))
            && let Some((alias, valid)) = self.local_aliases.get(mir_local)
            && *valid
            && Some(alias.as_str()) == target_alias
        {
            return true;
        }
        false
    }

    /// Emit `TrapIf { cond: !pred(local_name), code: TRAP_CONTRACT }` into `out` for every
    /// refinement predicate of `target_ty`.
    fn emit_predicates_into(
        &mut self,
        local_name: &str,
        local_ty: &MirType,
        preds: &[Expr],
        out: &mut Vec<MirStmt>,
    ) -> Result<(), MirError> {
        for pred in preds {
            let mut scope = BTreeMap::new();
            scope.insert("self".to_string(), (local_name.to_string(), local_ty.clone()));
            self.scopes.push(scope);
            let cond = self.lower_expr(pred, Some(&MirType::Bool));
            self.scopes.pop();
            let cond = cond?;
            self.flush(out);
            out.push(MirStmt::TrapIf { cond: not(cond), code: TRAP_CONTRACT });
        }
        Ok(())
    }

    /// Record alias provenance on a `let` binding (inferring from `src_expr` when unannotated)
    /// and emit inline refinement checks into `out`.
    // @sace-calls infer_expr_alias
    // @sace-calls record_local_alias
    // @sace-calls statically_refined
    // @sace-calls emit_predicates_into
    pub(super) fn finish_let_alias(
        &mut self,
        mir_name: &str,
        mir_ty: &MirType,
        decl_ty: Option<&TypeExpr>,
        src_expr: &Expr,
        out: &mut Vec<MirStmt>,
    ) -> Result<(), MirError> {
        let inferred;
        let alias_ty = match decl_ty {
            Some(ty) => ty,
            None => {
                inferred = self.infer_expr_alias(src_expr);
                let Some(ty) = inferred.as_ref() else {
                    return Ok(());
                };
                ty
            }
        };
        self.record_local_alias(mir_name, alias_ty);
        let preds = self.m.refined.predicates_for(alias_ty);
        if preds.is_empty() || self.statically_refined(src_expr, alias_ty) {
            return Ok(());
        }
        self.emit_predicates_into(mir_name, mir_ty, &preds, out)
    }

    /// Guard an expression-position value (`expr as Port`, constructor field, assignment rhs)
    /// in `self.pre`, returning a local reference when guarded or `val` unchanged when elided.
    // @sace-calls statically_refined
    // @sace-calls emit_predicates_into
    pub(super) fn guard_expr_pre(
        &mut self,
        val: MirExpr,
        target_ty: &TypeExpr,
        src_expr: &Expr,
    ) -> Result<MirExpr, MirError> {
        let preds = self.m.refined.predicates_for(target_ty);
        if preds.is_empty() || self.statically_refined(src_expr, target_ty) {
            return Ok(val);
        }
        let ty = val.ty.clone();
        let temp = self.fresh("$ref");
        self.pre.push(MirStmt::Let { name: temp.clone(), ty: ty.clone(), value: val });
        let mut checks = Vec::new();
        self.emit_predicates_into(&temp, &ty, &preds, &mut checks)?;
        self.pre.extend(checks);
        Ok(MirExpr::new(ty, MirExprKind::Local(temp)))
    }

    /// Determine the declared AST type of an assignment place if it names a refined alias.
    fn assign_place_alias_ty(&self, _target: &Expr, place: &MirPlace) -> Option<TypeExpr> {
        if place.fields.is_empty() {
            return self.local_aliases.get(&place.local).map(|(a, _)| TypeExpr::Named(a.clone()));
        }
        let root_ty = self
            .scopes
            .iter()
            .rev()
            .flat_map(|s| s.values())
            .find(|(l, _)| *l == place.local)
            .map(|(_, t)| t.clone())?;
        let MirType::Record(mut rec_name) = root_ty else {
            return None;
        };
        let mut cur_ty: Option<TypeExpr> = None;
        for field_name in &place.fields {
            let decl = self.m.record_decls.get(&rec_name)?;
            let field = decl.fields.iter().find(|f| f.name == *field_name)?;
            cur_ty = Some(field.ty.clone());
            if let MirType::Record(next) = self.m.resolve(&field.ty) {
                rec_name = next;
            }
        }
        cur_ty.filter(|t| self.m.refined.alias_name(t).is_some())
    }

    /// Guard an assignment's RHS when assigning into a refined-alias local or record field.
    // @sace-calls assign_place_alias_ty
    // @sace-calls guard_expr_pre
    pub(super) fn guard_assign_value(
        &mut self,
        target: &Expr,
        place: &MirPlace,
        val: MirExpr,
        src_expr: &Expr,
    ) -> Result<MirExpr, MirError> {
        let Some(alias_ty) = self.assign_place_alias_ty(target, place) else {
            return Ok(val);
        };
        let guarded = self.guard_expr_pre(val, &alias_ty, src_expr)?;
        if place.fields.is_empty()
            && let Some((_, valid)) = self.local_aliases.get_mut(&place.local)
        {
            *valid = true;
        }
        Ok(guarded)
    }

    /// Guard a record or choice variant constructor field when its declared type is a refined alias.
    // @sace-calls guard_expr_pre
    pub(super) fn guard_ctor_field(
        &mut self,
        owner: &str,
        field_name: &str,
        val: MirExpr,
        src_expr: &Expr,
    ) -> Result<MirExpr, MirError> {
        let field_ty = if let Some(rec) = self.m.record_decls.get(owner) {
            rec.fields.iter().find(|f| f.name == field_name).map(|f| f.ty.clone())
        } else if let Some((choice_name, idx)) = self.m.variants.get(owner) {
            self.m
                .choice_decls
                .get(choice_name)
                .and_then(|c| c.variants.get(*idx))
                .and_then(|v| v.fields.iter().find(|f| f.name == field_name))
                .map(|f| f.ty.clone())
        } else {
            None
        };
        let Some(field_ty) = field_ty else {
            return Ok(val);
        };
        self.guard_expr_pre(val, &field_ty, src_expr)
    }
}
