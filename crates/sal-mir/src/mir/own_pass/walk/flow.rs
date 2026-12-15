//! Control flow of the ownership walk: `If` / `Match` joins, loop fixpoints and jumps (R6).

use super::{Env, Walk, join_flow};
use crate::mir::own_pass::tracked;
use crate::mir::own_state::OwnState;
use crate::mir::{MirArm, MirError, MirExpr, MirPattern, MirStmt, for_head, mir_match_exhaustive};

/// `(loop exit, back edge)` of one walk of a loop body.
type LoopFlow = Result<(Option<Env>, Option<Env>), MirError>;

/// `break` / `continue` states of the innermost loop (R6).
#[derive(Default)]
pub(super) struct LoopFrame {
    depth: usize,
    breaks: Option<Env>,
    continues: Option<Env>,
}

impl Walk<'_> {
    // @sace-calls join_flow
    // @sace-calls close_borrows
    /// Record a `break` / `continue` state on the innermost loop; the point after it is unreachable.
    pub(super) fn jump(&mut self, env: Env, is_break: bool) -> Option<Env> {
        let depth = self.loops.last().map_or(0, |f| f.depth);
        let env = self.close_borrows(env, depth);
        if let Some(frame) = self.loops.last_mut() {
            let slot = if is_break { &mut frame.breaks } else { &mut frame.continues };
            *slot = join_flow(slot.take(), Some(env));
        }
        None
    }

    // @sace-calls join_flow
    // @sace-calls fixpoint
    // @sace-calls expr
    // @sace-calls block
    pub(super) fn while_loop(&mut self, entry: Env, cond: &mut MirExpr, body: &mut [MirStmt]) -> Result<Option<Env>, MirError> {
        self.fixpoint(entry, &mut |w: &mut Self, mut env: Env| {
            w.expr(&mut env, cond)?;
            w.loops.push(LoopFrame { depth: w.depth, ..LoopFrame::default() });
            let end = w.block(body, Some(env.clone()));
            let frame = w.loops.pop().unwrap_or_default();
            Ok((join_flow(Some(env), frame.breaks), join_flow(end?, frame.continues)))
        })
    }

    // @sace-calls join_flow
    // @sace-calls stmt
    // @sace-calls fixpoint
    // @sace-calls block
    // @sace-calls for_head
    /// `ForRange`: the invariant prefix runs before every bound test, including the last one.
    pub(super) fn for_loop(&mut self, entry: Env, body: &mut [MirStmt]) -> Result<Option<Env>, MirError> {
        let split = for_head(body).0.len();
        let (prefix, rest) = body.split_at_mut(split);
        self.fixpoint(entry, &mut |w: &mut Self, env: Env| {
            let mut head = Some(env);
            for stmt in &mut *prefix {
                let Some(env) = head else { break };
                head = w.stmt(stmt, env)?;
            }
            w.loops.push(LoopFrame { depth: w.depth, ..LoopFrame::default() });
            let end = w.block(rest, head.clone());
            let frame = w.loops.pop().unwrap_or_default();
            Ok((join_flow(head, frame.breaks), join_flow(end?, frame.continues)))
        })
    }

    // @sace-calls join_flow
    /// R6: iterate `once(head) -> (exit, back-edge)` until the head is stable (heads only grow,
    /// so each local rises at most 3 times), then walk once more with rewriting enabled.
    fn fixpoint(
        &mut self,
        entry: Env,
        once: &mut dyn FnMut(&mut Self, Env) -> LoopFlow,
    ) -> Result<Option<Env>, MirError> {
        let rewrite = std::mem::replace(&mut self.rewrite, false);
        let mut head = entry;
        let mut rounds = 0;
        loop {
            let (_, back) = once(self, head.clone())?;
            let next = join_flow(Some(head.clone()), back).unwrap_or_default();
            if next == head {
                break;
            }
            rounds += 1;
            if rounds > 3 * next.len() + 3 {
                return Err(MirError::Verify { scope: self.scope.clone(), message: "ownership loop head did not converge".to_string() });
            }
            head = next;
        }
        self.rewrite = rewrite;
        Ok(once(self, head)?.0)
    }

    // @sace-calls join_flow
    // @sace-calls tracked
    // @sace-calls expr
    // @sace-calls block
    // @sace-calls mir_match_exhaustive
    /// R6 `Match`: pattern bindings copy handles out of the scrutinee (`MaybeNull`); arms join.
    pub(super) fn match_arms(&mut self, mut env: Env, scrutinee: &mut MirExpr, arms: &mut [MirArm]) -> Result<Option<Env>, MirError> {
        self.expr(&mut env, scrutinee)?;
        let mut out = if mir_match_exhaustive(self.module, &scrutinee.ty, arms) { None } else { Some(env.clone()) };
        for arm in arms {
            let mut arm_env = env.clone();
            if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                arm_env.extend(bindings.iter().filter(|b| tracked(&b.ty)).map(|b| (b.local.clone(), OwnState::MaybeNull)));
            }
            let end = self.block(&mut arm.body, Some(arm_env))?;
            out = join_flow(out, end);
        }
        Ok(out)
    }
}
