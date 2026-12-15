//! `Secret<T>` exit-path rule of `verify_mir` (SAL 1.1.4 §1.3). Every owned secret binding
//! (a `take` parameter, a `let` or `$` temporary, a non-owning `match` binding whose recorded qualifiers give it
//! secret storage, [`crate::mir::secret_scrub::ScrubTable::place_qual`]) must be released by a `Drop` of the whole local on each exit path that leaves its scope: the
//! end of its block, `break` / `continue` out of its loop, and every `return` (the returned
//! local itself is moved to the caller). Compiler `$` temporaries holding secret storage are
//! checked the same way (Stress P0-09): only `$` holders of `Own` boxes are left to ownership,
//! which moves or releases them. No binding or signature may hold a secret the runtime cannot
//! scrub ([`secret_scrub_gap`]); such functions fail closed.

use super::{mir_match_exhaustive, verr};
use crate::mir::secret_scrub::{SecretQual, scrub_plan, secret_scrub_gap};
use crate::mir::{MirArm, MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType};
use sal_core::ast::ParamMode;

/// One lexical frame of tracked secret locals: `(name, live)` (`live` = not dropped yet).
type Frame = Vec<(String, bool)>;

struct Exits<'a> {
    mir: &'a MirModule,
    scope: &'a str,
    frames: Vec<Frame>,
    /// Frame count at entry of each enclosing loop body (`break` / `continue` leave those above).
    loops: Vec<usize>,
}

// @sace-calls gap
// @sace-calls tracked
// @sace-calls block
// @sace-calls leave
// @sace-calls ret_qual
// @sace-calls qual
/// Check `f`: no unscrubbable secret anywhere in its bindings, and a `Drop` on every exit path
/// of every tracked secret local.
pub(super) fn verify_secret_exits(mir: &MirModule, f: &MirFunction) -> Result<(), MirError> {
    let mut ex = Exits { mir, scope: &f.name, frames: Vec::new(), loops: Vec::new() };
    ex.gap("return type", &f.ret, mir.scrubs.ret_qual(&f.name))?;
    let mut root = Frame::new();
    for p in &f.params {
        ex.gap(&p.name, &p.ty, ex.qual(&p.name))?;
        if p.mode == ParamMode::Take && ex.tracked(&p.name, &p.ty) {
            root.push((p.name.clone(), true));
        }
    }
    ex.frames.push(root);
    if ex.block(&f.body, Frame::new())? {
        ex.leave(ex.frames.len().saturating_sub(1), None, "the end of the function")?;
    }
    Ok(())
}

impl Exits<'_> {
    // @sace-calls place_qual
    /// The recorded qualifiers of local `name`.
    fn qual(&self, name: &str) -> &SecretQual {
        self.mir.scrubs.place_qual(self.scope, name, &[])
    }

    // @sace-calls verr
    // @sace-calls secret_scrub_gap
    fn gap(&self, what: &str, ty: &MirType, qual: &SecretQual) -> Result<(), MirError> {
        match secret_scrub_gap(self.mir, ty, qual) {
            Some(why) => Err(verr(self.scope, format!("`{what}` ({ty:?}): {why}; the function is rejected"))),
            None => Ok(()),
        }
    }

    // @sace-calls scrub_plan
    // @sace-calls qual
    /// A binding that needs a `Drop` before it dies: it has secret storage (only a compiler `$`
    /// temporary holding `Own` boxes is left to ownership, which moves or releases it). No
    /// compiler binding is exempt: a release `match` payload binding (`$rb.N`) is a stack copy
    /// of its field, inline secret bytes included (Neon Sign-Off P0-2).
    fn tracked(&self, name: &str, ty: &MirType) -> bool {
        let left_to_owner = name.starts_with('$') && self.mir.needs_drop(ty);
        !left_to_owner && scrub_plan(self.mir, ty, self.qual(name)).is_some()
    }

    // @sace-calls verr
    /// Every live tracked local in frames `from..` (except the moved-out `keep`) is an error.
    fn leave(&self, from: usize, keep: Option<&str>, exit: &str) -> Result<(), MirError> {
        let live = self.frames.iter().skip(from).flatten().find(|(n, live)| *live && keep != Some(n.as_str()));
        match live {
            Some((name, _)) => Err(verr(self.scope, format!("secret local `{name}` is not dropped (scrubbed) before {exit}"))),
            None => Ok(()),
        }
    }

    /// Set the liveness of the innermost tracked `name` (untracked names are ignored).
    fn set_live(&mut self, name: &str, live: bool) {
        if let Some(entry) = self.frames.iter_mut().rev().flatten().find(|(n, _)| n == name) {
            entry.1 = live;
        }
    }

    // @sace-calls stmt
    // @sace-calls leave
    /// Walk `stmts` in a new frame seeded with `frame`; `Ok(true)` if control can fall off its end.
    fn block(&mut self, stmts: &[MirStmt], frame: Frame) -> Result<bool, MirError> {
        self.frames.push(frame);
        let mut falls = true;
        for stmt in stmts {
            if !falls {
                break;
            }
            falls = self.stmt(stmt)?;
        }
        if falls {
            self.leave(self.frames.len().saturating_sub(1), None, "the end of its scope")?;
        }
        self.frames.pop();
        Ok(falls)
    }

    // @sace-calls gap
    // @sace-calls tracked
    // @sace-calls set_live
    // @sace-calls leave
    // @sace-calls branches
    // @sace-calls arm_frame
    // @sace-calls arm_bindings
    // @sace-calls mir_match_exhaustive
    /// Track one statement; `Ok(false)` if it ends the path (`return`, `break`, a certain trap).
    fn stmt(&mut self, stmt: &MirStmt) -> Result<bool, MirError> {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                self.gap(name, ty, self.qual(name))?;
                if self.tracked(name, ty)
                    && let Some(frame) = self.frames.last_mut()
                {
                    // A zeroed `$` declaration (hoisted ahead of its statement) holds nothing until assigned.
                    frame.push((name.clone(), !(name.starts_with('$') && matches!(value.kind, MirExprKind::Zero))));
                }
            }
            MirStmt::Drop(place) if place.fields.is_empty() => self.set_live(&place.local, false),
            MirStmt::Assign { place, value } if place.fields.is_empty() && !matches!(value.kind, MirExprKind::Zero) => {
                self.set_live(&place.local, true);
            }
            MirStmt::Return(value) => {
                let keep = match value {
                    Some(MirExpr { kind: MirExprKind::Local(n), .. }) => Some(n.as_str()),
                    _ => None,
                };
                self.leave(0, keep, "`return`")?;
                return Ok(false);
            }
            MirStmt::Break | MirStmt::Continue => {
                let base = self.loops.last().copied().unwrap_or(0);
                self.leave(base, None, "`break` / `continue`")?;
                return Ok(false);
            }
            MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Bool(true), .. }, .. } => return Ok(false),
            MirStmt::If { then_body, else_body, .. } => {
                return self.branches(&[(then_body.as_slice(), Frame::new()), (else_body.as_slice(), Frame::new())], false);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => {
                self.loops.push(self.frames.len());
                let res = self.branches(&[(body.as_slice(), Frame::new())], true);
                self.loops.pop();
                res?;
            }
            MirStmt::Match { scrutinee, arms } => {
                let paths: Vec<(&[MirStmt], Frame)> = arms.iter().map(|a| (a.body.as_slice(), self.arm_frame(a))).collect();
                for (name, ty) in arms.iter().flat_map(arm_bindings) {
                    self.gap(name, ty, self.qual(name))?;
                }
                return self.branches(&paths, !mir_match_exhaustive(self.mir, &scrutinee.ty, arms));
            }
            _ => {}
        }
        Ok(true)
    }

    // @sace-calls arm_bindings
    // @sace-calls tracked
    /// Non-owning secret payload bindings of `arm` (copies; borrowed `Own` holders are not).
    fn arm_frame(&self, arm: &MirArm) -> Frame {
        let owned = arm_bindings(arm).filter(|(n, ty)| !self.mir.needs_drop(ty) && self.tracked(n, ty));
        owned.map(|(n, _)| (n.to_string(), true)).collect()
    }

    // @sace-calls block
    // @sace-calls merge
    /// Walk alternative `paths` from the current state; afterwards a local is live if it is live
    /// on any path that falls through (`skip`: the statement may also run none of them).
    fn branches(&mut self, paths: &[(&[MirStmt], Frame)], skip: bool) -> Result<bool, MirError> {
        let before = self.frames.clone();
        let mut merged: Option<Vec<Frame>> = skip.then(|| before.clone());
        for (body, frame) in paths {
            self.frames.clone_from(&before);
            if self.block(body, frame.clone())? {
                merged = Some(match merged {
                    Some(m) => merge(m, &self.frames),
                    None => self.frames.clone(),
                });
            }
        }
        let falls = merged.is_some();
        self.frames = merged.unwrap_or(before);
        Ok(falls)
    }
}

/// `(local, type)` of every payload binding of `arm`.
fn arm_bindings(arm: &MirArm) -> impl Iterator<Item = (&str, &MirType)> {
    let bindings = match &arm.pattern {
        MirPattern::Variant { bindings, .. } => bindings.as_slice(),
        _ => &[],
    };
    bindings.iter().map(|b| (b.local.as_str(), &b.ty))
}

/// Element-wise "live on either path" of two frame stacks of the same shape.
fn merge(mut a: Vec<Frame>, b: &[Frame]) -> Vec<Frame> {
    for (fa, fb) in a.iter_mut().zip(b) {
        for (ea, eb) in fa.iter_mut().zip(fb) {
            ea.1 |= eb.1;
        }
    }
    a
}

#[cfg(test)]
mod tests;
