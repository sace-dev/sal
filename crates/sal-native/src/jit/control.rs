//! Structured `SAL-MIR` control flow in Cranelift IR: `If`, `While`, `ForRange`, `Break` /
//! `Continue` (through a stack of `(break target, continue target)` blocks), and `Match`.
//!
//! `ForRange` evaluates `start` and `end` once, keeps the induction variable in an SSA
//! variable, and always routes `continue` through a dedicated step block that increments the
//! variable before re-testing `i < end` (so `continue` never spins). The test guarantees
//! `i <= MAX - 1`, so the step never wraps. `While` continues straight to its condition.
//! `Match` compares the discriminant (the `i64` tag at offset 0 of a choice, or the scalar
//! itself) arm by arm (integer literals outside the scrutinee's width are skipped); a variant
//! arm copies its payload fields into fresh locals.

use super::JitError;
use super::driver::scalar_type;
use super::expr::int_imm;
use super::lower::{Addr, FnLowerer, Local};
use sal_mir::mir::{MirArm, MirBinding, MirExpr, MirPattern, MirStmt, MirType};
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value, types};
use cranelift_module::{FuncId, FuncOrDataId, Module as ClifModule};

impl<M: ClifModule> FnLowerer<'_, '_, '_, M> {
    /// Start lowering into `block`.
    pub fn start(&mut self, block: Block) {
        self.b.switch_to_block(block);
        self.terminated = false;
    }

    // @sace-calls stmts
    /// Lower `body` into `block`, falling through to `next`; returns `true` if it terminated.
    pub fn branch(&mut self, block: Block, body: &[MirStmt], next: Block) -> Result<bool, JitError> {
        self.start(block);
        self.stmts(body)?;
        let term = self.terminated;
        if !term {
            self.b.ins().jump(next, &[]);
        }
        Ok(term)
    }

    /// Two-armed `If`; the merge block is only entered when some arm falls through.
    pub fn emit_if(&mut self, cond: &MirExpr, then_body: &[MirStmt], else_body: &[MirStmt]) -> Result<(), JitError> {
        let c = self.scalar(cond)?;
        let (then_b, else_b, merge) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().brif(c, then_b, &[], else_b, &[]);
        let then_term = self.branch(then_b, then_body, merge)?;
        let else_term = self.branch(else_b, else_body, merge)?;
        if then_term && else_term {
            self.terminated = true;
        } else {
            self.start(merge);
        }
        Ok(())
    }

    // @sace-calls law_tick
    /// Lower a loop body with `(exit, cont)` on the loop stack, falling through to `next`.
    fn loop_body(&mut self, block: Block, body: &[MirStmt], next: Block, exit: Block, cont: Block) -> Result<(), JitError> {
        let block = if let Some(FuncOrDataId::Func(step)) = self.module.get_name("$sal_law_step") {
            self.start(block);
            self.law_tick(step)?;
            let entered = self.b.create_block();
            self.b.ins().jump(entered, &[]);
            entered
        } else {
            block
        };
        self.loop_stack.push((exit, cont));
        let res = self.branch(block, body, next);
        self.loop_stack.pop();
        res.map(drop)
    }

    /// Consume one step of the `sal test` law budget through the JIT-only `$sal_law_step`
    /// trampoline (declared by `law_prop`, never an `RT_MANIFEST` runtime symbol), trapping
    /// with `u8::MAX` (budget exhausted) once it is spent.
    fn law_tick(&mut self, step: FuncId) -> Result<(), JitError> {
        let fref = self.module.declare_func_in_func(step, self.b.func);
        let tick = self.b.ins().iconst(types::I64, 0);
        let call = self.b.ins().call(fref, &[tick]);
        let Some(&exhausted) = self.b.inst_results(call).first() else {
            return self.err("`$sal_law_step` returned no value".to_string());
        };
        self.trap_if(exhausted, u8::MAX);
        Ok(())
    }

    // @sace-calls loop_body
    /// `while cond`: `continue` re-tests the condition.
    pub fn emit_while(&mut self, cond: &MirExpr, body: &[MirStmt]) -> Result<(), JitError> {
        let (head, body_b, exit) = (self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().jump(head, &[]);
        self.start(head);
        let c = self.scalar(cond)?;
        self.b.ins().brif(c, body_b, &[], exit, &[]);
        self.loop_body(body_b, body, head, exit, head)?;
        self.start(exit);
        Ok(())
    }

    // @sace-calls loop_body
    /// `for var in start..end` with a dedicated step block (the `continue` target).
    pub fn emit_for_range(&mut self, var: &str, ty: &MirType, start: &MirExpr, end: &MirExpr, body: &[MirStmt]) -> Result<(), JitError> {
        let MirType::Int(w) = ty else {
            return self.err(format!("`for` range over non-integer {ty:?}"));
        };
        let lo = self.scalar(start)?;
        let hi = self.scalar(end)?;
        let v = self.b.declare_var(scalar_type(ty));
        self.b.def_var(v, lo);
        self.locals.insert(var.to_string(), (Local::Var(v), ty.clone()));
        let (head, body_b, step, exit) = (self.b.create_block(), self.b.create_block(), self.b.create_block(), self.b.create_block());
        self.b.ins().jump(head, &[]);
        self.start(head);
        // @sace-calls for_head
        let (checks, body) = sal_mir::mir::for_head(body);
        self.stmts(checks)?;
        let i = self.b.use_var(v);
        let cc = if w.is_signed() { IntCC::SignedLessThan } else { IntCC::UnsignedLessThan };
        let c = self.b.ins().icmp(cc, i, hi);
        self.b.ins().brif(c, body_b, &[], exit, &[]);
        self.loop_body(body_b, body, step, exit, step)?;
        self.start(step);
        let cur = self.b.use_var(v);
        let next = self.b.ins().iadd_imm_s(cur, 1);
        self.b.def_var(v, next);
        self.b.ins().jump(head, &[]);
        self.start(exit);
        Ok(())
    }

    /// `break` (`is_break`) or `continue` to the innermost loop.
    pub fn emit_loop_exit(&mut self, is_break: bool) -> Result<(), JitError> {
        let Some(&(exit, cont)) = self.loop_stack.last() else {
            return self.err("`break` / `continue` outside of a loop");
        };
        self.b.ins().jump(if is_break { exit } else { cont }, &[]);
        self.terminated = true;
        Ok(())
    }

    // @sace-calls bind_payload
    // @sace-calls branch
    // @sace-calls clif_load_tag
    /// `match scrutinee` over variant tags, integer literals, booleans, and `_`.
    pub fn emit_match(&mut self, scrutinee: &MirExpr, arms: &[MirArm]) -> Result<(), JitError> {
        let (disc, base) = if scrutinee.ty.is_aggregate() {
            let base = self.agg_ptr(scrutinee)?;
            (self.clif_load_tag(&scrutinee.ty, base), Some(base))
        } else {
            (self.scalar(scrutinee)?, None)
        };
        let disc_ty = if base.is_some() { types::I64 } else { scalar_type(&scrutinee.ty) };
        let merge = self.b.create_block();
        let (mut falls, mut wildcard) = (false, false);
        for arm in arms {
            let expected = match &arm.pattern {
                MirPattern::Wildcard => {
                    wildcard = true;
                    let arm_b = self.b.create_block();
                    self.b.ins().jump(arm_b, &[]);
                    falls |= !self.branch(arm_b, &arm.body, merge)?;
                    break;
                }
                MirPattern::Variant { tag, .. } => i128::from(*tag),
                // A literal outside the scrutinee's width never matches (like WASM and the
                // interpreter); narrowing it to an immediate would alias an in-range value.
                MirPattern::Int(n) if matches!(&scrutinee.ty, MirType::Int(w) if disc_ty != types::I128 && !w.in_range(*n)) => continue,
                MirPattern::Int(n) => *n,
                MirPattern::Bool(v) => i128::from(*v),
            };
            let k = if disc_ty == types::I128 { self.wide_const(expected) } else { self.b.ins().iconst(disc_ty, int_imm(expected, disc_ty)) };
            let c = self.b.ins().icmp(IntCC::Equal, disc, k);
            let (arm_b, next) = (self.b.create_block(), self.b.create_block());
            self.b.ins().brif(c, arm_b, &[], next, &[]);
            self.start(arm_b);
            if let (MirPattern::Variant { tag, bindings, .. }, Some(base)) = (&arm.pattern, base) {
                self.bind_payload(&scrutinee.ty, *tag, bindings, base)?;
            }
            self.stmts(&arm.body)?;
            if !self.terminated {
                self.b.ins().jump(merge, &[]);
                falls = true;
            }
            self.start(next);
        }
        if !wildcard {
            self.b.ins().jump(merge, &[]);
            falls = true;
        }
        if falls {
            self.start(merge);
        } else {
            self.terminated = true;
        }
        Ok(())
    }

    // @sace-calls new_slot
    // @sace-calls copy_slot_value
    /// Copy each bound payload field of variant `tag` (choice at `base`) into a fresh local.
    fn bind_payload(&mut self, ty: &MirType, tag: i64, bindings: &[MirBinding], base: Value) -> Result<(), JitError> {
        let MirType::Choice(choice) = ty else {
            return self.err(format!("variant pattern on non-choice {ty:?}"));
        };
        let mir = self.mir();
        let variant = mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == tag));
        for bnd in bindings {
            let Some(field) = variant.and_then(|v| v.fields.iter().find(|f| f.name == bnd.field)) else {
                return self.err(format!("unknown payload field `{}`", bnd.field));
            };
            let src = self.at(base, field.offset);
            let local = if bnd.ty.is_aggregate() {
                let slot = self.new_slot(&bnd.ty);
                let dst = self.addr(Addr::Slot(slot));
                self.copy_slot_value(&bnd.ty, src, dst);
                Local::Mem(Addr::Slot(slot))
            } else {
                let v = self.load(&bnd.ty, src);
                let var = self.b.declare_var(scalar_type(&bnd.ty));
                self.b.def_var(var, v);
                Local::Var(var)
            };
            self.locals.insert(bnd.local.clone(), (local, bnd.ty.clone()));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::jit::JitBuildState;
    use sal_mir::mir::{MirPattern, MirStmt, lower_module_to_mir};
    use std::time::Instant;

    /// Rewrites every integer pattern `from` to `to`: the checker rejects out-of-range
    /// literals, so only a rewritten `SAL-MIR` module reaches the JIT with one.
    fn rewrite_int_patterns(stmts: &mut [MirStmt], from: i128, to: i128) {
        for stmt in stmts {
            match stmt {
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        if arm.pattern == MirPattern::Int(from) {
                            arm.pattern = MirPattern::Int(to);
                        }
                        rewrite_int_patterns(&mut arm.body, from, to);
                    }
                }
                MirStmt::If { then_body, else_body, .. } => {
                    rewrite_int_patterns(then_body, from, to);
                    rewrite_int_patterns(else_body, from, to);
                }
                MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => rewrite_int_patterns(body, from, to),
                _ => {}
            }
        }
    }

    // @sace-calls rewrite_int_patterns
    // @sace-calls prepare
    // @sace-calls finish
    #[test]
    fn out_of_range_int_patterns_never_match() -> Result<(), String> {
        let arms = "    case 1\n      1\n    case 255\n      2\n    case 0\n      3\n    case _\n      0\n  end\nend\n";
        let src = format!("function matchU8(k: Int) returns Int\n  let b = k as UInt8\n  return match b\n{arms}function matchI8(k: Int) returns Int\n  let b = k as Int8\n  return match b\n{}", arms.replace("case 255", "case 127"));
        let module = sal_core::parse_module(&src).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let mut mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        for f in &mut mir.functions {
            rewrite_int_patterns(&mut f.body, 1, if f.name == "matchU8" { -1 } else { 256 });
        }
        let compiled = JitBuildState::prepare(mir).and_then(|s| s.finish(Instant::now())).map_err(|e| e.to_string())?;
        // Truncated immediates would alias `-1` with `255u8` and `256` with `0i8`.
        let call = |name: &str, k: i64| compiled.call_i64(name, &[k]).map_err(|e| e.to_string());
        assert_eq!((call("matchU8", 255)?, call("matchU8", 7)?), (2, 0));
        assert_eq!((call("matchI8", 0)?, call("matchI8", 9)?), (3, 0));
        Ok(())
    }
}
