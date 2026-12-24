//! Contract clauses (`requires` / `ensures`) and the purity every specification shares.
//!
//! A specification (a contract clause, a loop `invariant` / `decreases` clause or a
//! quantifier) is checked at run time by the native targets and modelled as a pure term by
//! the proof backends, so both readings agree only when it has no observable effect: no
//! `io` / `ffi` / `alloc` (or any other) effect, no `edit` mutation, no `take` move, no
//! `try` early exit, no closure, and no call through a callback parameter, whose caller may
//! pass any closure of the same shape, effects and `edit` captures included (`SuspendPoly`).
//! The one exception is an `old(...)` entry snapshot, which may allocate the value it
//! snapshots (`old(makeOwn())`).

use super::fn_types::is_ho_param;
use super::loops::SpecContext;
use super::{FnChecker, LocalBinding};
use crate::ast::{ContractClause, Expr, FnDecl, FnSig, ParamMode, TypeExpr};

/// Checks `f`'s contract clauses as pure specifications, each on an immutable snapshot of
/// the parameters; an `ensures` clause also sees `result`.
pub(super) fn check_contracts(checker: &mut FnChecker<'_>, f: &FnDecl) {
    checker.in_contract = true;
    let saved_spec = checker.spec.replace(SpecContext::Pure);
    let contract_locals = checker.locals.clone();
    for clause in &f.contracts {
        checker.locals = contract_locals.clone();
        checker.moved_ids.clear();
        let (expr, span, keyword) = match clause {
            ContractClause::Requires(expr, span) => (expr, *span, "requires"),
            ContractClause::Ensures(expr, span) => (expr, *span, "ensures"),
            ContractClause::Decreases(expr, span) => (expr, *span, "decreases"),
        };
        checker.in_ensures = keyword == "ensures";
        if checker.in_ensures {
            let id = checker.next_binding_id;
            checker.next_binding_id += 1;
            let result = LocalBinding { id, ty: f.sig.ret.clone(), mutable: false, is_must: false, span, scope: 0 };
            checker.locals.insert("result".to_string(), result);
        }
        if let Some(ty) = checker.check_expr(expr)
            && keyword != "decreases"
            && ty != TypeExpr::named("Bool")
        {
            checker.push(span, format!("`{keyword}` clause must evaluate to `Bool`, got `{ty}`"), None);
        }
        checker.in_ensures = false;
    }
    checker.locals = contract_locals;
    checker.moved_ids.clear();
    checker.in_contract = false;
    checker.spec = saved_spec;
}

impl FnChecker<'_> {
    /// Checking a specification: a contract or loop clause, a quantifier or an `old(...)`.
    pub(super) fn spec_pure(&self) -> bool {
        matches!(self.spec, Some(SpecContext::Pure | SpecContext::Snapshot))
    }

    /// A call to `sig` breaks specification purity: it has an effect (other than `alloc`
    /// inside an `old(...)` snapshot) or mutates an `edit` argument.
    // @sace-calls spec_pure
    pub(super) fn impure_spec_call(&self, sig: &FnSig) -> bool {
        let snapshot = self.spec == Some(SpecContext::Snapshot);
        self.spec_pure()
            && (sig.effects.effects.iter().any(|e| !(snapshot && e == "alloc"))
                || sig.params.iter().any(|p| p.mode == ParamMode::Edit))
    }

    /// `name` is one of this function's own non-escaping callback parameters, which a caller
    /// may instantiate with an effectful or state-mutating closure.
    // @sace-calls is_own_param
    // @sace-calls is_ho_param
    fn is_poly_callback(&self, name: &str) -> bool {
        self.locals.get(name).is_some_and(|b| self.is_own_param(name, b))
            && self.sig.params.iter().any(|p| p.name == name && is_ho_param(p))
    }

    /// Rejects a specification node that is impure by itself: a mode-qualified (`edit` /
    /// `take`) argument, `try`, a closure, an indirect call, or a callback parameter that is
    /// called or forwarded.
    // @sace-calls spec_pure
    // @sace-calls is_poly_callback
    pub(super) fn check_spec_expr_node(&mut self, expr: &Expr) {
        if !self.spec_pure() {
            return;
        }
        let invalid = match expr {
            Expr::Call { args, .. } | Expr::MethodCall { args, .. } => args.iter().any(|a| a.mode != ParamMode::Read),
            Expr::Try { .. } | Expr::Closure { .. } | Expr::CallExpr { .. } => true,
            _ => false,
        };
        if invalid {
            self.push(expr.span(), "specification must be pure: no edit, take, try or closures".to_string(), None);
        }
        if let Expr::Var(name, _) | Expr::Call { callee: name, .. } = expr
            && self.is_poly_callback(name)
        {
            self.push(
                expr.span(),
                format!("specification cannot call or pass callback parameter `{name}`: a caller may supply an effectful or state-mutating closure"),
                Some("compute the value in the body instead".to_string()),
            );
        }
    }
}
