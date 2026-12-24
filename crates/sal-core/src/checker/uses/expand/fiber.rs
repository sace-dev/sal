//! Name expansion in `scope`, `spawn` and `select`.

use super::UseExpander;
use crate::ast::FiberStmt;

impl UseExpander<'_> {
    /// The binding of an arm hides an imported name in the body of that arm only.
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
