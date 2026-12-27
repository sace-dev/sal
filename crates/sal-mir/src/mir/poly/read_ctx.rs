//! `R5` read sites: where a borrowed container read (`listGet`, `mapGet`, `mapValAt`,
//! `queuePeek`, `poolGet`) sits in its function's AST, so lowering aliases the read's child
//! handles only when its value can outlive the statement (a binding, a return, a stored or
//! mutated value) and keeps a transient read (a projection, a query, a write's source)
//! borrowed, with no alias left to leak.

use sal_core::ast::{CallArg, Expr, FnDecl, MatchArm, Pattern, Stmt};
use sal_core::builtins::lookup_builtin;

/// A container op that mutates or drops its container (`C`) argument: a borrowed child handed to
/// one as the container must be aliased first (`R5` forbids mutating it in place).
pub(super) fn mutating_op(callee: &str) -> bool {
    lookup_builtin(callee).is_some_and(|spec| spec.container.is_some() && spec.handle.mutates())
}

/// A container op that may release stored children (overwrite, remove, pop, drop), which would
/// leave a borrowed read of the same container dangling.
pub(super) fn releasing_op(callee: &str) -> bool {
    lookup_builtin(callee).is_some_and(|spec| spec.releases_children)
}

/// How the statement holding a read uses the root expression the read sits in.
#[derive(Clone, Copy)]
pub(super) enum Root<'a> {
    /// `let` / assignment / `return` value, or the value of an expression-valued block.
    Bind,
    /// An expression statement: the value is discarded.
    Discard,
    /// A `match` scrutinee: its bindings live through the arms.
    Scrutinee(&'a [MatchArm]),
    /// A condition, loop bound or assignment target.
    Other,
}

/// A read call located by [`find_read`].
pub(super) struct ReadSite<'a> {
    pub root: Root<'a>,
    /// Expressions from the statement's root expression down to the read call (inclusive).
    pub path: Vec<&'a Expr>,
}

enum Hit<'a> {
    No,
    Here,
    Nested(ReadSite<'a>),
}

// @sace-calls in_stmts
/// The site of the call whose argument list is `args` (by address) in `decl`'s body; `None`
/// when lowering is not walking `decl`'s own AST (contracts, synthesized calls).
pub(super) fn find_read<'a>(decl: &'a FnDecl, args: &[CallArg]) -> Option<ReadSite<'a>> {
    if args.is_empty() {
        return None;
    }
    in_stmts(&decl.body, args, false)
}

// @sace-calls in_stmt
fn in_stmts<'a>(stmts: &'a [Stmt], args: &[CallArg], value_block: bool) -> Option<ReadSite<'a>> {
    stmts.iter().find_map(|s| in_stmt(s, args, value_block))
}

// @sace-calls in_root
// @sace-calls in_stmts
/// `value_block`: the statements are an `if` / `match` expression's branch, so a trailing
/// expression statement is the branch value (bound), not discarded.
fn in_stmt<'a>(s: &'a Stmt, args: &[CallArg], value_block: bool) -> Option<ReadSite<'a>> {
    match s {
        Stmt::Let { value, .. } => in_root(value, Root::Bind, args),
        Stmt::Assign { target, value, .. } => in_root(value, Root::Bind, args).or_else(|| in_root(target, Root::Other, args)),
        Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            in_root(cond, Root::Other, args).or_else(|| in_stmts(then_body, args, false)).or_else(|| in_stmts(else_body, args, false))
        }
        Stmt::While { cond, body, .. } => in_root(cond, Root::Other, args).or_else(|| in_stmts(body, args, false)),
        Stmt::ForRange { start, end, body, .. } => {
            in_root(start, Root::Other, args).or_else(|| in_root(end, Root::Other, args)).or_else(|| in_stmts(body, args, false))
        }
        Stmt::ForEach { iter, body, .. } => in_root(iter, Root::Other, args).or_else(|| in_stmts(body, args, false)),
        Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => in_stmts(body, args, false),
        Stmt::Fiber(fiber) => fiber.arms.iter().find_map(|a| {
            a.args.iter().find_map(|arg| in_root(&arg.expr, Root::Other, args)).or_else(|| in_stmts(&a.body, args, false))
        }),
        Stmt::Match { scrutinee, arms, .. } => {
            in_root(scrutinee, Root::Scrutinee(arms), args).or_else(|| arms.iter().find_map(|a| in_stmts(&a.body, args, false)))
        }
        Stmt::Return { value, .. } => value.as_ref().and_then(|v| in_root(v, Root::Bind, args)),
        Stmt::Expr { expr, .. } => in_root(expr, if value_block { Root::Bind } else { Root::Discard }, args),
        Stmt::Break(_) | Stmt::Continue(_) => None,
    }
}

// @sace-calls in_expr
fn in_root<'a>(e: &'a Expr, root: Root<'a>, args: &[CallArg]) -> Option<ReadSite<'a>> {
    let mut path = Vec::new();
    match in_expr(e, args, &mut path) {
        Hit::No => None,
        Hit::Here => Some(ReadSite { root, path }),
        Hit::Nested(site) => Some(site),
    }
}

// @sace-calls first_hit
// @sace-calls in_root
// @sace-calls in_stmts
/// Search `e`, extending `path` while descending; branch bodies, scrutinees and closures start
/// sites of their own.
fn in_expr<'a>(e: &'a Expr, args: &[CallArg], path: &mut Vec<&'a Expr>) -> Hit<'a> {
    path.push(e);
    let nested = |site: Option<ReadSite<'a>>| site.map_or(Hit::No, Hit::Nested);
    let hit = match e {
        Expr::Call { args: a, .. } if std::ptr::eq(a.as_ptr(), args.as_ptr()) && a.len() == args.len() => Hit::Here,
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => {
            in_expr(expr, args, path)
        }
        Expr::FieldAccess { base, .. } => in_expr(base, args, path),
        Expr::Unsafe { body, .. } => nested(in_stmts(body, args, false)),
        Expr::Binary { lhs, rhs, .. } => first_hit([&**lhs, &**rhs], args, path),
        Expr::Call { args: a, .. } => first_hit(a.iter().map(|c| &c.expr), args, path),
        Expr::CallExpr { callee, args: a, .. } => first_hit(std::iter::once(&**callee).chain(a.iter().map(|c| &c.expr)), args, path),
        Expr::MethodCall { receiver, args: a, .. } => first_hit(std::iter::once(&**receiver).chain(a.iter().map(|c| &c.expr)), args, path),
        Expr::ArrayLit { elements, .. } => first_hit(elements.iter(), args, path),
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => match in_expr(cond, args, path) {
            Hit::No => nested(in_stmts(then_body, args, true).or_else(|| in_stmts(else_body, args, true))),
            hit => hit,
        },
        Expr::Match { scrutinee, arms, .. } => {
            nested(in_root(scrutinee, Root::Scrutinee(arms), args).or_else(|| arms.iter().find_map(|a| in_stmts(&a.body, args, true))))
        }
        Expr::Closure { body, .. } => nested(in_stmts(body, args, false)),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => Hit::No,
    };
    if matches!(hit, Hit::No) {
        path.pop();
    }
    hit
}

// @sace-calls in_expr
/// The first of `children` holding the read.
fn first_hit<'a>(children: impl IntoIterator<Item = &'a Expr>, args: &[CallArg], path: &mut Vec<&'a Expr>) -> Hit<'a> {
    for child in children {
        match in_expr(child, args, path) {
            Hit::No => {}
            hit => return hit,
        }
    }
    Hit::No
}

// @sace-calls reads_only_stmts
/// `true` if every arm of a `match` over a borrowed read only *queries* its pattern bindings
/// (Neon B P0-2): each use is an argument of a builtin that neither mutates nor drops it, or an
/// operand of an operator or condition. A binding returned, bound, assigned, stored, passed to a
/// user function, mutated, captured or left as the arm's value escapes the read's statement and
/// needs its own alias (shadowing is ignored, which only over-approximates).
pub(super) fn arms_only_read(arms: &[MatchArm]) -> bool {
    arms.iter().all(|arm| {
        let bindings = arm.pattern.bound_names();
        bindings.is_empty() || reads_only_stmts(&arm.body, &bindings)
    })
}

// @sace-calls reads_only
fn reads_only_stmts(stmts: &[Stmt], names: &[String]) -> bool {
    stmts.iter().all(|s| match s {
        Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => reads_only(value, names, false),
        Stmt::Assign { target, value, .. } => reads_only(target, names, false) && reads_only(value, names, false),
        Stmt::Return { value, .. } => value.as_ref().is_none_or(|v| reads_only(v, names, false)),
        Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => reads_only(cond, names, true) && reads_only_stmts(then_body, names) && reads_only_stmts(else_body, names),
        Stmt::While { cond, body, .. } => reads_only(cond, names, true) && reads_only_stmts(body, names),
        Stmt::ForRange { start, end, body, .. } => reads_only(start, names, true) && reads_only(end, names, true) && reads_only_stmts(body, names),
        Stmt::ForEach { iter, body, .. } => reads_only(iter, names, true) && reads_only_stmts(body, names),
        Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => reads_only_stmts(body, names),
        // Another fiber may keep the binding.
        Stmt::Fiber(_) => false,
        Stmt::Match { scrutinee, arms, .. } => reads_only(scrutinee, names, false) && arms.iter().all(|a| reads_only_stmts(&a.body, names)),
        Stmt::Break(_) | Stmt::Continue(_) => true,
    })
}

// @sace-calls reads_only_stmts
// @sace-calls mutating_op
/// `true` unless a binding of `names` (or a field of one) sits in `e` outside a query position;
/// `query`: `e` itself is such a position.
fn reads_only(e: &Expr, names: &[String], query: bool) -> bool {
    let mut root = e;
    while let Expr::FieldAccess { base, .. } = root {
        root = base.as_ref();
    }
    if let Expr::Var(n, _) = root
        && names.contains(n)
    {
        return query;
    }
    match e {
        Expr::Call { callee, args, .. } => {
            let q = lookup_builtin(callee).is_some() && !mutating_op(callee);
            args.iter().all(|a| reads_only(&a.expr, names, q))
        }
        Expr::Binary { lhs, rhs, .. } => reads_only(lhs, names, true) && reads_only(rhs, names, true),
        Expr::Unary { expr, .. } => reads_only(expr, names, true),
        Expr::Unsafe { body, .. } => reads_only_stmts(body, names),
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } | Expr::FieldAccess { base: expr, .. } => {
            reads_only(expr, names, false)
        }
        Expr::CallExpr { callee, args, .. } | Expr::MethodCall { receiver: callee, args, .. } => {
            reads_only(callee, names, false) && args.iter().all(|a| reads_only(&a.expr, names, false))
        }
        Expr::ArrayLit { elements, .. } => elements.iter().all(|x| reads_only(x, names, false)),
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => reads_only(cond, names, true) && reads_only_stmts(then_body, names) && reads_only_stmts(else_body, names),
        Expr::Match { scrutinee, arms, .. } => reads_only(scrutinee, names, false) && arms.iter().all(|a| reads_only_stmts(&a.body, names)),
        Expr::Closure { body, .. } => !any_in_stmts(body, &mut |x| matches!(x, Expr::Var(n, _) if names.contains(n))),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => true,
    }
}

// @sace-calls any_in_stmts
/// `true` if some expression of `e` (pre-order, including `e`) satisfies `pred`.
pub(super) fn any_in_expr(e: &Expr, pred: &mut dyn FnMut(&Expr) -> bool) -> bool {
    if pred(e) {
        return true;
    }
    match e {
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => {
            any_in_expr(expr, pred)
        }
        Expr::FieldAccess { base, .. } => any_in_expr(base, pred),
        Expr::Unsafe { body, .. } => any_in_stmts(body, pred),
        Expr::Binary { lhs, rhs, .. } => any_in_expr(lhs, pred) || any_in_expr(rhs, pred),
        Expr::Call { args, .. } => args.iter().any(|a| any_in_expr(&a.expr, pred)),
        Expr::CallExpr { callee, args, .. } => any_in_expr(callee, pred) || args.iter().any(|a| any_in_expr(&a.expr, pred)),
        Expr::MethodCall { receiver, args, .. } => any_in_expr(receiver, pred) || args.iter().any(|a| any_in_expr(&a.expr, pred)),
        Expr::ArrayLit { elements, .. } => elements.iter().any(|x| any_in_expr(x, pred)),
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => any_in_expr(cond, pred) || any_in_stmts(then_body, pred) || any_in_stmts(else_body, pred),
        Expr::Match { scrutinee, arms, .. } => any_in_expr(scrutinee, pred) || arms.iter().any(|a| any_in_stmts(&a.body, pred)),
        Expr::Closure { body, .. } => any_in_stmts(body, pred),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => false,
    }
}

// @sace-calls any_in_expr
/// [`any_in_expr`] over every expression of `stmts`, nested blocks included.
pub(super) fn any_in_stmts(stmts: &[Stmt], pred: &mut dyn FnMut(&Expr) -> bool) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } => any_in_expr(value, pred),
        Stmt::Assign { target, value, .. } => any_in_expr(target, pred) || any_in_expr(value, pred),
        Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => any_in_expr(cond, pred) || any_in_stmts(then_body, pred) || any_in_stmts(else_body, pred),
        Stmt::While { cond, body, .. } => any_in_expr(cond, pred) || any_in_stmts(body, pred),
        Stmt::ForRange { start, end, body, .. } => any_in_expr(start, pred) || any_in_expr(end, pred) || any_in_stmts(body, pred),
        Stmt::ForEach { iter, body, .. } => any_in_expr(iter, pred) || any_in_stmts(body, pred),
        Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => any_in_stmts(body, pred),
        Stmt::Fiber(fiber) => fiber.arms.iter().any(|a| a.args.iter().any(|arg| any_in_expr(&arg.expr, pred)) || any_in_stmts(&a.body, pred)),
        Stmt::Match { scrutinee, arms, .. } => any_in_expr(scrutinee, pred) || arms.iter().any(|a| any_in_stmts(&a.body, pred)),
        Stmt::Return { value, .. } => value.as_ref().is_some_and(|v| any_in_expr(v, pred)),
        Stmt::Expr { expr, .. } => any_in_expr(expr, pred),
        Stmt::Break(_) | Stmt::Continue(_) => false,
    })
}
