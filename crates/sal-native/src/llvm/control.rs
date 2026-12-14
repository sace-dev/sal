//! Structured control flow in LLVM IR: `If`, `While`, `ForRange`, and `Match` dispatch, with
//! `Break` / `Continue` resolved through a stack of `(break target, continue target)` labels.
//!
//! `ForRange` evaluates `start` and `end` once, keeps the induction variable in an entry
//! `alloca`, and always routes `continue` through a dedicated step (latch) block that executes
//! `i = add iN i, 1` before re-testing `i < end`, so a `continue` can never spin forever. The
//! test `i < end` guarantees `i <= MAX - 1`, so the step is `add nsw` / `add nuw` (never wraps).
//! `While` continues straight to its condition block.
//!
//! Integer range facts (see [`super::range`]) flow along the same structure: branches join,
//! loop heads forget every local the body writes, and a `ForRange` with bounded accumulators
//! gets a guarded fast copy (see [`super::range_loop`]) next to the original checked loop.

use super::func::FnEmitter;
use super::range::{self, IntRange, RangeEnv};
use super::range_loop;
use super::{LlvmError, llvm_ty};
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType, ViewOp};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Join `env` into the facts of the paths reaching a merge block so far.
fn merge_range_env(acc: &mut Option<RangeEnv>, env: &RangeEnv) {
    *acc = Some(match acc.take() {
        None => env.clone(),
        Some(prev) => range::join_env(&prev, env),
    });
}

/// `(place, a, b)` when every arm of a `match` only writes an integer constant `c` to the same
/// scalar local (`$br = c`), with `c == a * key + b` for the arm's tag / `Bool` key; `a` and `b`
/// and every output fit `i64`, so wrapping `i64` arithmetic yields every `c` exactly.
fn ll_affine_arms(arms: &[MirArm]) -> Option<(&MirPlace, i128, i128)> {
    let mut points = Vec::with_capacity(arms.len());
    let mut target: Option<&MirPlace> = None;
    for arm in arms {
        let key = match &arm.pattern {
            MirPattern::Variant { tag, bindings, .. } if bindings.is_empty() => i128::from(*tag),
            MirPattern::Bool(b) => i128::from(*b),
            _ => return None,
        };
        let [MirStmt::Assign { place, value: MirExpr { kind: MirExprKind::Int(c), .. } }] = arm.body.as_slice() else {
            return None;
        };
        if !place.fields.is_empty() || !matches!(place.ty, MirType::Int(_)) || target.is_some_and(|t| t.local != place.local) {
            return None;
        }
        target = Some(place);
        points.push((key, *c));
    }
    let place = target?;
    if llvm_ty(&place.ty) == "i128" {
        return None;
    }
    let (k0, c0) = *points.first()?;
    let a = match points.iter().find(|(k, _)| *k != k0) {
        Some(&(k1, c1)) if c1.checked_sub(c0)? % (k1 - k0) == 0 => c1.checked_sub(c0)? / (k1 - k0),
        Some(_) => return None,
        None => 0,
    };
    let b = c0.checked_sub(a.checked_mul(k0)?)?;
    let fits = |v: i128| i64::try_from(v).is_ok();
    (fits(a) && fits(b) && points.iter().all(|&(k, c)| fits(c) && a.checked_mul(k).and_then(|p| p.checked_add(b)) == Some(c))).then_some((place, a, b))
}

impl FnEmitter<'_> {
    // @sace-calls ll_affine_arms
    // @sace-calls place_addr
    // @sace-calls join_env
    /// An exhaustive `match` whose arms write `a * key + b` to one local, as straight-line
    /// arithmetic on the discriminant `disc` (an `i64` tag / `Bool`) instead of a `switch`.
    fn emit_affine_match(&mut self, disc: &str, arms: &[MirArm]) -> Result<bool, LlvmError> {
        let Some((place, a, b)) = ll_affine_arms(arms) else { return Ok(false) };
        let scaled = match a {
            0 => "0".to_string(),
            1 => disc.to_string(),
            _ => self.assign(&format!("mul i64 {disc}, {a}")),
        };
        let wide = if b == 0 { scaled } else { self.assign(&format!("add i64 {scaled}, {b}")) };
        let (addr, ty) = self.place_addr(place)?;
        let lt = llvm_ty(&ty);
        let v = if lt == "i64" { wide } else { self.assign(&format!("trunc i64 {wide} to {lt}")) };
        self.store(&ty, &v, &addr);
        let base = std::mem::take(&mut self.ranges);
        let mut merged: Option<RangeEnv> = None;
        for arm in arms {
            if let [MirStmt::Assign { place, value }] = arm.body.as_slice() {
                let mut env = base.clone();
                self.rcx.assign(&mut env, place, value);
                merge_range_env(&mut merged, &env);
            }
        }
        self.ranges = merged.unwrap_or(base);
        Ok(true)
    }

    // @sace-calls join_env
    // @sace-calls refine_on_edge
    /// Two-armed `If`; the merge block is only opened when some arm falls through.
    pub(super) fn emit_if(&mut self, cond: &MirExpr, then_body: &[MirStmt], else_body: &[MirStmt]) -> Result<(), LlvmError> {
        let c = self.cond_i1(cond)?;
        let (then_l, else_l, merge) = (self.label("then"), self.label("else"), self.label("endif"));
        self.emit(&format!("br i1 {c}, label %{then_l}, label %{else_l}"));
        let mut else_env = self.ranges.clone();
        self.rcx.refine_on_edge(cond, false, &mut else_env);
        self.rcx.refine_on_edge(cond, true, &mut self.ranges);
        let then_term = self.branch(&then_l, then_body, &merge)?;
        let then_env = std::mem::replace(&mut self.ranges, else_env);
        let else_term = self.branch(&else_l, else_body, &merge)?;
        match (then_term, else_term) {
            (true, true) => {
                self.terminated = true;
                return Ok(());
            }
            (false, true) => self.ranges = then_env,
            (true, false) => {}
            (false, false) => self.ranges = range::join_env(&then_env, &self.ranges),
        }
        self.start_block(&merge);
        Ok(())
    }

    /// Emit a loop body with `(exit, cont)` on the loop stack, falling through to `next`.
    fn loop_body(&mut self, label: &str, body: &[MirStmt], next: &str, exit: &str, cont: &str) -> Result<(), LlvmError> {
        self.loop_stack.push((exit.to_string(), cont.to_string()));
        let res = self.branch(label, body, next);
        self.loop_stack.pop();
        res.map(drop)
    }

    // @sace-calls loop_body
    // @sace-calls loop_head_env
    // @sace-calls loop_exit_env
    // @sace-calls refine_on_edge
    /// `while cond`: `continue` re-tests the condition. The body starts from the loop's
    /// inductive head facts ([`range::RangeCx::loop_head_env`]).
    pub(super) fn emit_while(&mut self, cond: &MirExpr, body: &[MirStmt]) -> Result<(), LlvmError> {
        let entry = std::mem::take(&mut self.ranges);
        let head_env = self.rcx.loop_head_env(body, &entry, &|e| self.rcx.refine_on_edge(cond, true, e));
        self.ranges = head_env.clone();
        let (head, body_l, exit) = (self.label("while"), self.label("body"), self.label("endwhile"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        let c = self.cond_i1(cond)?;
        self.emit(&format!("br i1 {c}, label %{body_l}, label %{exit}"));
        self.rcx.refine_on_edge(cond, true, &mut self.ranges);
        let body_entry = self.ranges.clone();
        self.loop_body(&body_l, body, &head, &exit, &head)?;
        self.ranges = self.rcx.loop_exit_env(body, Some(cond), head_env, &body_entry);
        self.start_block(&exit);
        Ok(())
    }

    // @sace-calls loop_body
    /// One copy of a `for` loop over the induction slot `slot` (bound `hi`), exiting to `exit`.
    fn emit_for_loop(&mut self, (w, head_range): (IntWidth, Option<(&str, IntRange)>), slot: &str, hi: &str, exit: &str, body: &[MirStmt], unroll4: bool) -> Result<(), LlvmError> {
        let ty = &MirType::Int(w);
        let lt = llvm_ty(ty);
        let (head, body_l, step) = (self.label("for"), self.label("forbody"), self.label("forstep"));
        self.emit(&format!("br label %{head}"));
        self.start_block(&head);
        // @sace-calls for_head
        let (checks, body) = sal_mir::mir::for_head(body);
        if !checks.is_empty() {
            // Body range and view facts depend on i < hi, which is not yet known.
            let ranges = std::mem::take(&mut self.ranges);
            let bounds = std::mem::take(&mut self.view_bounds);
            // Invariants also run on exit. Keep the inclusive induction interval,
            // without carrying the body's strict upper bound onto that edge.
            if let Some((name, interval)) = head_range {
                self.ranges.insert(name.to_owned(), interval);
            }
            self.stmts(checks)?;
            self.ranges = ranges;
            self.view_bounds = bounds;
        }
        let i = self.load(ty, slot);
        let pred = if w.is_signed() { "slt" } else { "ult" };
        let c = self.assign(&format!("icmp {pred} {lt} {i}, {hi}"));
        self.emit(&format!("br i1 {c}, label %{body_l}, label %{exit}"));
        self.loop_body(&body_l, body, &step, exit, &step)?;
        self.start_block(&step);
        let cur = self.load(ty, slot);
        let no_wrap = if w.is_signed() { "nsw" } else { "nuw" };
        let next = self.assign(&format!("add {no_wrap} {lt} {cur}, 1"));
        self.store(ty, &next, slot);
        if unroll4 {
            self.st.fast_loops += 1;
            let id = 2 * self.st.fast_loops - 1;
            self.emit(&format!("br label %{head}, !llvm.loop !{id}"));
        } else {
            self.emit(&format!("br label %{head}"));
        }
        Ok(())
    }

    // @sace-calls is_escaped
    // @sace-calls refine_decls
    /// `(var, view, length word)` when `for var in start..sliceLength(view)` (or `strSliceLength`)
    /// keeps `0 <= var < len(view)` in every iteration: `start >= 0`, `var` is an `Int` the body
    /// never writes, and the body never writes, redeclares, or lends `view` (so the length word
    /// read once for `end` is the one every `sliceGet(view, var)` would compare against).
    fn for_view_bound(&self, var: &str, ty: &MirType, start: IntRange, end: &MirExpr, body: &[MirStmt], assigned: &BTreeSet<String>) -> Option<(String, String, u32)> {
        let MirExprKind::View { op, args } = &end.kind else { return None };
        let word = match op {
            ViewOp::SliceLength => 1,
            ViewOp::StrLength => 2,
            _ => return None,
        };
        let [MirExpr { kind: MirExprKind::Local(view), .. }] = args.as_slice() else { return None };
        let mut declared = BTreeSet::new();
        super::range_refine::refine_decls(body, &mut declared);
        let stable = |n: &str| !assigned.contains(n) && !declared.contains(n) && !self.rcx.is_escaped(n);
        let int64 = *ty == MirType::Int(IntWidth::Int64);
        (start.lo >= 0 && int64 && stable(var) && stable(view)).then(|| (var.to_string(), view.clone(), word))
    }

    // @sace-calls expr_range
    // @sace-calls full
    // @sace-calls is_escaped
    // @sace-calls for_view_bound
    // @sace-calls emit_for_loop
    // @sace-calls plan_for_fast_path
    // @sace-calls assigned_locals
    // @sace-calls forget_root
    // @sace-calls loop_head_env
    // @sace-calls loop_exit_env
    // @sace-calls int_const
    /// `for var in start..end` with a dedicated step block (the `continue` target). When
    /// [`range_loop::plan_for_fast_path`] proves the body's accumulators cannot overflow for
    /// `end <= end_max`, a guarded fast copy runs first; every other `end` takes the checked copy.
    pub(super) fn emit_for_range(&mut self, var: &str, ty: &MirType, start: &MirExpr, end: &MirExpr, body: &[MirStmt]) -> Result<(), LlvmError> {
        let MirType::Int(w) = *ty else {
            return self.err(format!("`for` range over non-integer {ty:?}"));
        };
        let start_r = self.expr_range(start).unwrap_or(IntRange::full(w));
        let end_r = self.expr_range(end).unwrap_or(IntRange::full(w));
        let lo = self.scalar(start)?;
        let hi = self.scalar(end)?;
        let slot = self.alloca(ty);
        self.store(ty, &lo, &slot);
        self.locals.insert(var.to_string(), (slot.clone(), ty.clone()));
        let exit = self.label("endfor");
        let mut entry = std::mem::take(&mut self.ranges);
        range::forget_root(&mut entry, var);
        let assigned = range::assigned_locals(body);
        let var_hi = end_r.hi.min(IntRange::full(w).hi) - 1;
        let fixed = !assigned.contains(var) && !self.rcx.is_escaped(var);
        let head_range = fixed.then_some((var, IntRange { lo: start_r.lo, hi: start_r.hi.max(end_r.hi) }));
        let var_r = (fixed && start_r.lo <= var_hi).then_some(IntRange { lo: start_r.lo, hi: var_hi });
        let enter = |e: &mut RangeEnv| {
            range::forget_root(e, var);
            e.extend(var_r.map(|r| (var.to_string(), r)));
        };
        let head_env = self.rcx.loop_head_env(body, &entry, &enter);
        let mut checked_env = head_env.clone();
        enter(&mut checked_env);
        let view_bound = self.for_view_bound(var, ty, start_r, end, body, &assigned);
        let pushed = view_bound.is_some();
        self.view_bounds.extend(view_bound);
        if let Some(plan) = range_loop::plan_for_fast_path(&self.rcx, var, w, start_r, body, &entry, &head_env) {
            let pred = if w.is_signed() { "sle" } else { "ule" };
            let bound = plan.end_max.to_string();
            let fits = self.assign(&format!("icmp {pred} {} {hi}, {bound}", llvm_ty(ty)));
            let (fast_l, checked_l) = (self.label("forfast"), self.label("forchecked"));
            self.emit(&format!("br i1 {fits}, label %{fast_l}, label %{checked_l}"));
            self.start_block(&fast_l);
            self.ranges = plan.env;
            // @sace-calls ll_should_unroll4
            let unroll4 = self.st.unroll_fast_loops && super::inline::ll_should_unroll4(self.mir, body);
            self.emit_for_loop((w, head_range), &slot, &hi, &exit, body, unroll4)?;
            self.start_block(&checked_l);
        }
        let body_entry = checked_env.clone();
        self.ranges = checked_env;
        self.emit_for_loop((w, head_range), &slot, &hi, &exit, body, false)?;
        if pushed {
            self.view_bounds.pop();
        }
        self.ranges = self.rcx.loop_exit_env(body, None, head_env, &body_entry);
        self.start_block(&exit);
        Ok(())
    }

    /// `break` (`is_break`) or `continue` to the innermost loop.
    pub(super) fn emit_loop_exit(&mut self, is_break: bool) -> Result<(), LlvmError> {
        let Some((exit, cont)) = self.loop_stack.last().cloned() else {
            return self.err("`break` / `continue` outside of a loop");
        };
        let target = if is_break { exit } else { cont };
        self.emit(&format!("br label %{target}"));
        self.terminated = true;
        Ok(())
    }

    /// Copy the payload fields bound by `arm` (a variant of `choice` at `base`) into fresh locals.
    fn bind_variant_fields(&mut self, arm: &MirArm, base: &str, choice: &str) -> Result<(), LlvmError> {
        let MirPattern::Variant { tag, bindings, .. } = &arm.pattern else {
            return Ok(());
        };
        let mir = self.mir;
        let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
        for b in bindings {
            let Some(field) = variant.and_then(|v| v.fields.iter().find(|f| f.name == b.field)) else {
                return self.err(format!("unknown payload field `{}`", b.field));
            };
            let src = self.gep(base, field.offset);
            let slot = self.alloca(&b.ty);
            self.copy_value(&b.ty, &src, &slot);
            self.locals.insert(b.local.clone(), (slot, b.ty.clone()));
        }
        Ok(())
    }

    // @sace-calls bind_variant_fields
    // @sace-calls merge_range_env
    // @sace-calls forget_bindings
    // @sace-calls int_const
    // @sace-calls ll_load_tag
    // @sace-calls emit_affine_match
    /// `match` as one `switch` on the tag / value; a covered choice default branches to
    /// `unreachable`, a covered `Bool` default to the `true` arm (any non-zero byte is `true`).
    /// An exhaustive `match` that writes an affine function of the tag to one local (an enum
    /// encoding such as `case A -> 0, case B -> 1`) is emitted as arithmetic instead.
    pub(super) fn emit_match(&mut self, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), LlvmError> {
        let (disc, disc_ty, base) = if scrutinee.ty.is_aggregate() {
            let base = self.agg_ptr(scrutinee)?;
            // @sace-calls select_zero_default
            if self.select_zero_default(scrutinee, &base, arms)? { return Ok(()); }
            (self.ll_load_tag(&scrutinee.ty, &base), "i64", Some(base))
        } else {
            (self.scalar(scrutinee)?, llvm_ty(&scrutinee.ty), None)
        };
        // @sace-calls select_tag_test
        if base.is_some() && self.select_tag_test(&disc, arms)? { return Ok(()); }
        // @sace-calls select_literal_match
        if base.is_none() && self.select_literal_match(&disc, &scrutinee.ty, arms)? { return Ok(()); }
        let merge = self.label("endmatch");
        let mut cases: Vec<(i128, String, &MirArm)> = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        let mut wildcard: Option<(String, &MirArm)> = None;
        for arm in arms {
            let expected = match &arm.pattern {
                MirPattern::Wildcard => {
                    wildcard = Some((self.label("arm"), arm));
                    break;
                }
                MirPattern::Variant { tag, .. } => i128::from(*tag),
                MirPattern::Int(n) => *n,
                MirPattern::Bool(b) => i128::from(*b),
            };
            if seen.insert(expected) {
                cases.push((expected, self.label("arm"), arm));
            }
        }
        let exhaustive = wildcard.is_none()
            && match &scrutinee.ty {
                MirType::Bool => seen.contains(&0) && seen.contains(&1),
                MirType::Choice(choice) => self.mir.choices.get(choice).is_some_and(|c| {
                    !c.variants.is_empty() && c.variants.iter().all(|v| seen.contains(&i128::from(v.tag)))
                }),
                _ => false,
            };
        if exhaustive && disc_ty == "i64" && self.emit_affine_match(&disc, arms)? {
            return Ok(());
        }
        let bool_true = (exhaustive && scrutinee.ty == MirType::Bool)
            .then(|| cases.iter().find(|c| c.0 == 1).map(|c| c.1.clone()))
            .flatten();
        let dead_default = (exhaustive && bool_true.is_none()).then(|| self.label("match_unreach"));
        let default_label = match (&wildcard, &bool_true, &dead_default) {
            (Some((wl, _)), _, _) => wl.clone(),
            (None, Some(tl), _) => tl.clone(),
            (None, None, Some(dl)) => dl.clone(),
            (None, None, None) => merge.clone(),
        };
        let base_env = self.ranges.clone();
        let mut merged = (wildcard.is_none() && !exhaustive).then(|| base_env.clone());
        if cases.is_empty() {
            self.emit(&format!("br label %{default_label}"));
        } else {
            let mut sw = format!("switch {disc_ty} {disc}, label %{default_label} [\n");
            for (expected, label, _) in &cases {
                let k = super::expr::int_const(*expected, &scrutinee.ty);
                let _ = writeln!(sw, "    {disc_ty} {k}, label %{label}");
            }
            sw.push_str("  ]");
            self.emit(&sw);
        }
        for (_, label, arm) in cases {
            self.ranges = base_env.clone();
            range::forget_bindings(&mut self.ranges, arm);
            self.start_block(&label);
            if let (Some(base), MirType::Choice(choice)) = (&base, &scrutinee.ty) {
                self.bind_variant_fields(arm, base, choice)?;
            }
            self.stmts(&arm.body)?;
            if !self.terminated {
                self.emit(&format!("br label %{merge}"));
                merge_range_env(&mut merged, &self.ranges);
            }
        }
        if let Some((wl, arm)) = wildcard {
            self.ranges = base_env.clone();
            if !self.branch(&wl, &arm.body, &merge)? {
                merge_range_env(&mut merged, &self.ranges);
            }
        } else if let Some(dl) = dead_default {
            self.start_block(&dl);
            self.emit("unreachable");
        }
        if let Some(env) = merged {
            self.ranges = env;
            self.start_block(&merge);
        } else {
            self.ranges = base_env;
            self.terminated = true;
        }
        Ok(())
    }
}
