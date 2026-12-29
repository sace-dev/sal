//! Checks of `scope`, `spawn` and `select`.
//!
//! * Each needs `concurrent` in the effects of the function around it.
//! * A `scope` body is an ordinary block with the scope's name bound in it.
//! * A `spawn` body runs in another fiber: it returns `Unit`, has the effects of the function
//!   around it, owns what it was given by `take`, and only reads the other outer bindings.
//! * A `select` runs exactly one arm. What `take` gives to any arm is gone behind the `select`.

use super::branch_expr::check_branch_body;
use super::match_stmt::check_block_local_must_leaks;
use super::resolve::Resolver;
use super::{FnChecker, LocalBinding, defer};
use crate::ast::{
    CallArg, EffectSet, Expr, FiberArm, FiberKind, FiberStmt, FiberWait, FnSig, ParamMode, Span, TypeExpr, Visibility,
};
use std::collections::{BTreeMap, BTreeSet};

/// The type that the name of a `scope` has. The language brings it along, so nothing declares it.
pub(super) const SCOPE_TYPE: &str = "Scope";

impl Resolver<'_> {
    /// The binding of an arm is local to its body.
    pub(super) fn fiber(&mut self, fiber: &mut FiberStmt) {
        for arm in &mut fiber.arms {
            arm.args.iter_mut().for_each(|arg| self.expr(&mut arg.expr));
            let saved = self.locals.clone();
            self.locals.extend(arm.binding.iter().cloned());
            self.stmts(&mut arm.body);
            self.locals = saved;
        }
    }
}

impl FnChecker<'_> {
    /// Checks `fiber`; `true` if control never goes on behind it.
    // @sace-calls check_scope
    // @sace-calls check_spawn
    // @sace-calls check_select
    // @sace-calls missing_effects
    // @sace-calls effects_hint
    pub(super) fn check_fiber_stmt(&mut self, fiber: &FiberStmt) -> bool {
        let needed = EffectSet { effects: BTreeSet::from(["concurrent".to_string()]) };
        if !needed.is_subset_of(&self.sig.effects) {
            let missing = super::hints::missing_effects(&self.sig.effects, &needed);
            self.push(
                fiber.span,
                format!(
                    "effect violation: `{}` (effects {}) cannot use `{}`; missing effects {missing}",
                    self.sig.name,
                    self.sig.effects,
                    fiber.kind.word()
                ),
                Some(super::hints::effects_hint(&self.sig.name, &self.sig.effects, &missing)),
            );
        }
        match (fiber.kind, fiber.arms.as_slice()) {
            (FiberKind::Scope, [arm]) => self.check_scope(arm),
            (FiberKind::Spawn, [arm]) => {
                self.check_spawn(arm);
                false
            }
            (_, arms) => self.check_select(arms, fiber.span),
        }
    }

    fn bind_fiber_name(&mut self, name: &str, ty: TypeExpr, is_must: bool, span: Span) {
        let id = self.next_binding_id;
        self.next_binding_id += 1;
        let binding = LocalBinding { id, ty, mutable: true, is_must, span, scope: self.depth + 1 };
        self.locals.insert(name.to_string(), binding);
    }

    /// The scope is not `must` for its body: the statement itself exits it.
    // @sace-calls bind_fiber_name
    fn check_scope(&mut self, arm: &FiberArm) -> bool {
        let before = self.scope_state();
        if let Some(name) = &arm.binding {
            self.bind_fiber_name(name, TypeExpr::named(SCOPE_TYPE), false, arm.span);
        }
        let returned = check_branch_body(self, &arm.body, arm.span, None);
        if !returned {
            check_block_local_must_leaks(self, &before, arm.span);
        }
        self.locals = before.locals;
        self.deferred_must_ids = before.deferred_ids;
        returned
    }

    /// Checks one argument and moves what `take` names. The result is its type and the moved binding.
    // @sace-calls check_take_var
    // @sace-calls borrow_place
    // @sace-calls check_not_borrowed
    // @sace-calls mark_must_moved
    fn check_fiber_arg(&mut self, arg: &CallArg, expected: Option<&TypeExpr>) -> (Option<TypeExpr>, Option<u64>) {
        match (arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(name, span)) => {
                let ty = self.check_take_var(name, *span, arg.span, expected);
                let Some(id) = self.locals.get(name).map(|local| local.id) else { return (ty, None) };
                self.check_not_borrowed(name, arg.span, "move (`take`)");
                self.mark_must_moved(name, id, arg.span);
                (ty, Some(id))
            }
            (ParamMode::Edit, place) => {
                match place.root_var().map(|root| (root, self.locals.get(root).map(|local| local.mutable))) {
                    Some((root, Some(true))) => self.check_not_borrowed(root, arg.span, "mutate (`edit`)"),
                    Some((root, Some(false))) => self.push(
                        arg.span,
                        format!("cannot pass immutable binding `{root}` as `edit`"),
                        Some(format!("declare `{root}` as `var` or `edit`")),
                    ),
                    _ => self.push(arg.span, "an `edit` argument must be a mutable variable or field", None),
                }
                (self.borrow_place(place), None)
            }
            (_, value) => (self.check_expr_for_sink(value, expected), None),
        }
    }

    // @sace-calls check_fiber_arg
    // @sace-calls check_no_unconsumed_must
    fn check_spawn(&mut self, arm: &FiberArm) {
        if arm.args.first().is_none_or(|scope| scope.mode != ParamMode::Edit) {
            self.push(arm.span, "`spawn` needs its scope as the first argument: `spawn(edit scope) do`", None);
        }
        let outer = self.locals.clone();
        let mut moved_ids = self.moved_ids.clone();
        let mut given: BTreeMap<&str, ParamMode> = BTreeMap::new();
        for arg in &arm.args {
            let _ = self.check_fiber_arg(arg, None);
            if let Some(name) = arg.expr.root_var() {
                given.insert(name, arg.mode);
            }
        }
        let table = self.table;
        let mut next_binding_id = self.next_binding_id;
        let mut locals = BTreeMap::new();
        for (name, mut local) in outer {
            local.scope = 0;
            local.is_must = false;
            match given.get(name.as_str()) {
                Some(ParamMode::Take) => {
                    // The fiber owns the value under a new identity.
                    if moved_ids.contains(&local.id) {
                        moved_ids.insert(next_binding_id);
                    }
                    local.id = next_binding_id;
                    next_binding_id += 1;
                    local.mutable = true;
                    local.is_must = table.is_must_type(&local.ty);
                }
                Some(ParamMode::Edit) => {}
                Some(ParamMode::Read) | None => local.mutable = false,
            }
            locals.insert(name, local);
        }
        let sig = FnSig {
            name: format!("spawn in {}", self.sig.name),
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: Vec::new(),
            params: Vec::new(),
            ret: TypeExpr::unit(),
            effects: self.sig.effects.clone(),
            namespace: self.sig.namespace.clone(),
            visibility: Visibility::Public,
            span: arm.span,
        };
        let mut fiber = FnChecker {
            symbol: self.symbol,
            sig: &sig,
            table,
            locals,
            moved_ids,
            next_binding_id,
            diags: &mut *self.diags,
            in_ensures: false,
            in_contract: false,
            spec: None,
            depth: self.depth,
            loop_stack: Vec::new(),
            diverged_expr: false,
            slice_borrows: self.slice_borrows.clone(),
            handle_aliases: self.handle_aliases.clone(),
            temp_borrows: Vec::new(),
            closure_edits: self.closure_edits.clone(),
            call_seed: Vec::new(),
            deferred_must_ids: BTreeSet::new(),
            defer_frames: vec![defer::DeferFrame::default()],
            defer_pending_mutated: BTreeSet::new(),
            in_defer: false,
            legacy_handles: self.legacy_handles.clone(),
            read_only: self.read_only.clone(),
        };
        let returned = fiber.check_stmts(&arm.body);
        fiber.pop_defer_frame(!returned, arm.span);
        if !returned {
            fiber.check_no_unconsumed_must(arm.span);
        }
        self.next_binding_id = fiber.next_binding_id;
    }

    /// Checks the arguments of an arm. The results are the type of the received value and the
    /// bindings that `take` moved.
    // @sace-calls check_fiber_arg
    fn check_select_args(&mut self, arm: &FiberArm) -> (Option<TypeExpr>, Vec<u64>) {
        let (word, count) = (arm.wait.word(), arm.wait.arity());
        if arm.args.len() != count {
            self.push(arm.span, format!("`{word}` in `select` takes {count} argument(s), got {}", arm.args.len()), None);
        }
        let mut item = None;
        let mut moved = Vec::new();
        for (index, arg) in arm.args.iter().enumerate() {
            let limit = (arm.wait == FiberWait::After).then(|| TypeExpr::named("Int"));
            let expected = if index == 1 { item.as_ref() } else { limit.as_ref() };
            let (ty, id) = self.check_fiber_arg(arg, expected);
            moved.extend(id);
            if let (Some(want), Some(got)) = (expected, &ty)
                && !self.table.type_assignable(got, want)
            {
                self.push(arg.span, format!("`{word}` in `select` needs `{want}`, got `{got}`"), None);
            }
            if index == 0 && arm.wait != FiberWait::After {
                let end = if arm.wait == FiberWait::Receive { "ChannelReceiver" } else { "ChannelSender" };
                match ty {
                    Some(TypeExpr::Generic { name, mut args }) if args.len() == 1 && name.rsplit("::").next() == Some(end) => {
                        item = args.pop();
                    }
                    Some(other) => {
                        self.push(arg.span, format!("`{word}` in `select` needs a `{end}`, got `{other}`"), None);
                    }
                    None => {}
                }
            }
        }
        (item, moved)
    }

    // @sace-calls check_select_args
    // @sace-calls bind_fiber_name
    // @sace-calls one_branch_hint
    fn check_select(&mut self, arms: &[FiberArm], span: Span) -> bool {
        if arms.is_empty() {
            self.push(span, "`select` needs at least one arm", None);
            return false;
        }
        let before = self.scope_state();
        let mut given: BTreeSet<u64> = BTreeSet::new();
        let mut open_arms: Vec<BTreeSet<u64>> = Vec::new();
        for arm in arms {
            self.restore_scope_state(before.clone());
            let (item, moved) = self.check_select_args(arm);
            given.extend(moved);
            if let Some(name) = &arm.binding {
                // Without a type for the value the arguments already have an error.
                let Some(ty) = item else { continue };
                let is_must = self.table.is_must_type(&ty);
                self.bind_fiber_name(name, ty, is_must, arm.span);
            }
            if !check_branch_body(self, &arm.body, arm.span, None) {
                check_block_local_must_leaks(self, &before, arm.span);
                open_arms.push(self.moved_ids.clone());
            }
        }
        self.restore_scope_state(before.clone());
        for (name, local) in &before.locals {
            let moved = open_arms.iter().filter(|ids| ids.contains(&local.id)).count();
            if local.is_must && moved > 0 && moved < open_arms.len() && !given.contains(&local.id) {
                self.push(
                    span,
                    format!("linear `must` value `{name}` is consumed on only some arms of `select`"),
                    Some(super::hints::one_branch_hint(name, "select")),
                );
            }
            if moved > 0 || given.contains(&local.id) {
                self.moved_ids.insert(local.id);
            }
        }
        open_arms.is_empty()
    }
}
