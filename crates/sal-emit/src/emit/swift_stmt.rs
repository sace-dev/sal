//! `SAL-MIR` function and statement printer for the Swift 6 emitter: `let` / `var` from a
//! per-function mutation scan, collision-free Swift names for compiler locals (`$t.1`, `x.1`),
//! `inout` `edit` parameters, labelled `while` / `stride` loops (so `break` escapes a `switch`),
//! exhaustive `switch`es, bounds-checked `arraySet`, and `TrapIf` through `salTrap`.

#![forbid(unsafe_code)]

use super::swift_rt::swift_ident;
use super::{TARGET, heap_error, param_sig, swift_ty, type_ident};
use crate::emit::EmitError;
use crate::emit::common::unsupported;
use sal_mir::mir::{MirArg, MirArm, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirPlace, MirStmt, MirType};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// One node visited by [`visit_block`] (pre-order).
#[derive(Clone, Copy)]
pub(super) enum Visit<'a> {
    Stmt(&'a MirStmt),
    Expr(&'a MirExpr),
}

// @sace-calls visit_expr
pub(super) fn visit_block<'a>(body: &'a [MirStmt], f: &mut dyn FnMut(Visit<'a>)) {
    for stmt in body {
        f(Visit::Stmt(stmt));
        let (exprs, blocks): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
            MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body.as_slice(), else_body.as_slice()]),
            MirStmt::While { cond, body } => (vec![cond], vec![body.as_slice()]),
            MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body.as_slice()]),
            MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
            MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
        };
        exprs.into_iter().for_each(|e| visit_expr(e, f));
        blocks.into_iter().for_each(|b| visit_block(b, f));
    }
}

pub(super) fn visit_expr<'a>(e: &'a MirExpr, f: &mut dyn FnMut(Visit<'a>)) {
    f(Visit::Expr(e));
    let kids: Vec<&MirExpr> = match &e.kind {
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![&**x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    kids.into_iter().for_each(|k| visit_expr(k, f));
}

/// `true` for a name Swift can spell as-is (`swift_ident` back-quotes reserved words).
fn is_plain(name: &str) -> bool {
    name != "_" && name.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') && name.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// Per-function printing state.
pub(super) struct FnCx<'m> {
    pub(super) mir: &'m MirModule,
    /// Swift names of the locals that are not plain identifiers (`$t.1`, `x.1`, `_`).
    names: BTreeMap<String, String>,
    /// Every Swift local name in use (plain locals and generated names).
    taken: BTreeSet<String>,
    /// Locals assigned, `arraySet`, or passed as `edit` (declared `var`).
    mutated: BTreeSet<String>,
    /// Enclosing loops; loop `d` is labelled `salLoop{d}`.
    loops: usize,
    pub(super) ret: &'m MirType,
    /// View locals and the array place / view each borrows (`swift_view` writes them back).
    pub(super) views: BTreeMap<String, &'m MirExpr>,
}

impl<'m> FnCx<'m> {
    // @sace-calls visit_block
    // @sace-calls is_plain
    // @sace-calls fresh
    // @sace-calls view_root
    // @sace-calls mark_view_roots
    fn new(mir: &'m MirModule, f: &'m MirFunction) -> Self {
        let mut locals: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let (mut mutated, mut views) = (BTreeSet::new(), BTreeMap::new());
        visit_block(&f.body, &mut |node| match node {
            Visit::Stmt(MirStmt::Let { name, value, .. }) => {
                if let Some(root) = super::swift_view::view_root(value) {
                    views.insert(name.clone(), root);
                }
                locals.push(name.as_str());
            }
            Visit::Stmt(MirStmt::ForRange { var: name, .. }) => locals.push(name.as_str()),
            Visit::Stmt(MirStmt::Match { arms, .. }) => {
                locals.extend(arms.iter().filter_map(|a| if let MirPattern::Variant { bindings, .. } = &a.pattern { Some(bindings) } else { None }).flatten().map(|b| b.local.as_str()));
            }
            Visit::Stmt(MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. }) => {
                mutated.insert(place.local.clone());
            }
            Visit::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) => {
                mutated.extend(args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.clone()) } else { None }));
            }
            _ => {}
        });
        super::swift_view::mark_view_roots(&views, &mut mutated);
        let taken = locals.iter().filter(|n| is_plain(n)).map(|n| (*n).to_string()).collect();
        let mut cx = Self { mir, names: BTreeMap::new(), taken, mutated, loops: 0, ret: &f.ret, views };
        for name in locals.into_iter().filter(|n| !is_plain(n)) {
            let fresh = cx.fresh(&format!("sal_{}", name.replace('$', "").replace('.', "_")));
            cx.names.insert(name.to_string(), fresh);
        }
        cx
    }

    /// A Swift local name unused in this function.
    pub(super) fn fresh(&mut self, base: &str) -> String {
        let mut name = base.to_string();
        while self.taken.contains(&name) {
            name.push('_');
        }
        self.taken.insert(name.clone());
        name
    }

    // @sace-calls swift_ident
    pub(super) fn local(&self, name: &str) -> String {
        self.names.get(name).cloned().unwrap_or_else(|| swift_ident(name))
    }

    // @sace-calls local
    // @sace-calls swift_ident
    pub(super) fn place(&self, p: &MirPlace) -> String {
        p.fields.iter().fold(self.local(&p.local), |acc, f| format!("{acc}.{}", swift_ident(f)))
    }

    // @sace-calls stmt_viewed
    fn block(&mut self, out: &mut String, body: &[MirStmt], ind: usize) -> Result<(), EmitError> {
        body.iter().try_for_each(|s| self.stmt_viewed(out, s, ind))
    }

    // @sace-calls expr
    // @sace-calls local
    // @sace-calls place
    // @sace-calls cond
    // @sace-calls swift_ty
    // @sace-calls if_chain
    // @sace-calls loop_stmt
    // @sace-calls array_set
    // @sace-calls switch
    // @sace-calls heap_error
    // @sace-calls reads_place
    pub(super) fn stmt(&mut self, out: &mut String, s: &MirStmt, ind: usize) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        match s {
            MirStmt::Let { name, ty, value } => {
                // The value first, so an unsupported builtin is named before its result type.
                let v = self.expr(value)?;
                let kw = if self.mutated.contains(name) { "var" } else { "let" };
                let _ = writeln!(out, "{pad}{kw} {}: {} = {v}", self.local(name), swift_ty(ty)?);
            }
            // Swift rejects assigning a variable to itself; it is a no-op either way.
            MirStmt::Assign { place, value } if super::swift_expr::reads_place(value, place) => {}
            MirStmt::Assign { place, value } => {
                let _ = writeln!(out, "{pad}{} = {}", self.place(place), self.expr(value)?);
            }
            MirStmt::If { cond, then_body, else_body } => self.if_chain(out, (cond, then_body, else_body), ind, false)?,
            MirStmt::While { .. } | MirStmt::ForRange { .. } => self.loop_stmt(out, s, ind)?,
            MirStmt::Break | MirStmt::Continue => {
                let depth = self.loops.checked_sub(1).ok_or_else(|| unsupported(TARGET, "`break` / `continue` outside a loop"))?;
                let kw = if matches!(s, MirStmt::Break) { "break" } else { "continue" };
                let _ = writeln!(out, "{pad}{kw} salLoop{depth}");
            }
            MirStmt::ArraySet { place, index, value } => self.array_set(out, place, (index, value), &pad)?,
            MirStmt::Match { scrutinee, arms } => self.switch(out, scrutinee, arms, ind)?,
            MirStmt::TrapIf { cond, code } => {
                let _ = writeln!(out, "{pad}if {} {{ salTrap({code}) }}", self.cond(cond)?);
            }
            MirStmt::Return(Some(e)) if *self.ret != MirType::Unit => {
                let _ = writeln!(out, "{pad}return {}", self.expr(e)?);
            }
            MirStmt::Return(value) => {
                if let Some(e) = value.as_ref().filter(|e| !matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_))) {
                    let _ = writeln!(out, "{pad}{}", self.expr(e)?);
                }
                let _ = writeln!(out, "{pad}return");
            }
            MirStmt::Expr(e) => {
                let discard = if e.ty == MirType::Unit { "" } else { "_ = " };
                let _ = writeln!(out, "{pad}{discard}{}", self.expr(e)?);
            }
            MirStmt::Drop(_) => return Err(heap_error("`Own` drop")),
        }
        Ok(())
    }

    /// `if` / `else if` / `else` (a lone nested `If` in an `else` continues the chain).
    // @sace-calls cond
    // @sace-calls block
    pub(super) fn if_chain(&mut self, out: &mut String, (cond, then_body, else_body): (&MirExpr, &[MirStmt], &[MirStmt]), ind: usize, chained: bool) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let c = self.cond(cond)?;
        let _ = if chained { writeln!(out, "{pad}}} else if {c} {{") } else { writeln!(out, "{pad}if {c} {{") };
        self.block(out, then_body, ind + 4)?;
        if let [MirStmt::If { cond, then_body, else_body }] = else_body {
            return self.if_chain(out, (cond, then_body, else_body), ind, true);
        }
        if !else_body.is_empty() {
            let _ = writeln!(out, "{pad}}} else {{");
            self.block(out, else_body, ind + 4)?;
        }
        let _ = writeln!(out, "{pad}}}");
        Ok(())
    }

    /// `salLoopN: while c { .. }`, and a `for v in a..b` as a `while` over a hidden cursor
    /// stepped before the body: `do { var cur = a; let end = b; salLoopN: while cur < end {
    /// let v = cur; cur += 1; .. } }` (bounds evaluated once, an empty range when `a >= b`,
    /// `continue` always steps, and the step never overflows because `cur < end <= T.max`, so
    /// full-width `Int64` / `UInt64` ranges work where `stride` traps on `Int` distances).
    // @sace-calls cond
    // @sace-calls expr
    // @sace-calls local
    // @sace-calls block
    // @sace-calls fresh
    // @sace-calls swift_ty
    fn loop_stmt(&mut self, out: &mut String, s: &MirStmt, ind: usize) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let depth = self.loops;
        let (body, inner) = match s {
            MirStmt::While { cond, body } => {
                let _ = writeln!(out, "{pad}salLoop{depth}: while {} {{", self.cond(cond)?);
                (body, ind)
            }
            MirStmt::ForRange { var, ty, start, end, body } => {
                let (v, t) = (self.local(var), swift_ty(ty)?);
                let (lo, hi) = (self.expr(start)?, self.expr(end)?);
                let (cur, lim) = (self.fresh("sal_cur"), self.fresh("sal_end"));
                let _ = writeln!(out, "{pad}do {{\n{pad}    var {cur}: {t} = {lo}\n{pad}    let {lim}: {t} = {hi}");
                let _ = writeln!(out, "{pad}    salLoop{depth}: while {cur} < {lim} {{");
                let kw = if self.mutated.contains(var) { "var" } else { "let" };
                let _ = writeln!(out, "{pad}        {kw} {v}: {t} = {cur}\n{pad}        {cur} += 1");
                (body, ind + 4)
            }
            _ => return Err(unsupported(TARGET, "loop statement")),
        };
        self.loops += 1;
        let res = self.block(out, body, inner + 4);
        self.loops -= 1;
        res?;
        let _ = writeln!(out, "{}}}", " ".repeat(inner));
        if inner != ind {
            let _ = writeln!(out, "{pad}}}");
        }
        Ok(())
    }

    /// `place[salIdx(i, N)] = v`, binding index then value first unless both are plain reads
    /// (the bounds check runs after both are evaluated). A `sliceSet` on an `ArraySlice` view
    /// binds both, then applies `salSliceGet`'s bounds check and stores at the view's own
    /// `startIndex + i`.
    // @sace-calls expr
    // @sace-calls place
    // @sace-calls fresh
    // @sace-calls is_plain_read
    fn array_set(&mut self, out: &mut String, place: &MirPlace, (index, value): (&MirExpr, &MirExpr), pad: &str) -> Result<(), EmitError> {
        let (i, v, slot) = (self.expr(index)?, self.expr(value)?, self.place(place));
        let len = match &place.ty {
            MirType::Array(_, len) => *len,
            MirType::Slice(_) => {
                let (ti, tv) = (self.fresh("sal_si"), self.fresh("sal_sv"));
                let check = format!("guard {ti} >= 0, {ti} < Int64({slot}.count) else {{ fatalError(\"SAL slice index out of bounds\") }}");
                let _ = writeln!(out, "{pad}do {{ let {ti} = Int64({i}); let {tv} = {v}; {check}; {slot}[{slot}.startIndex + Int({ti})] = {tv} }}");
                return Ok(());
            }
            other => return Err(unsupported(TARGET, format!("`arraySet` on `{other:?}`"))),
        };
        if super::swift_expr::is_plain_read(index) && super::swift_expr::is_plain_read(value) {
            let _ = writeln!(out, "{pad}{slot}[salIdx({i}, {len})] = {v}");
        } else {
            let (ti, tv) = (self.fresh("sal_ai"), self.fresh("sal_av"));
            let _ = writeln!(out, "{pad}do {{ let {ti} = {i}; let {tv} = {v}; {slot}[salIdx({ti}, {len})] = {tv} }}");
        }
        Ok(())
    }

    /// `true` when Swift sees `switch scrutinee` over `arms` as exhaustive without a `default`.
    fn exhaustive(&self, scrutinee: &MirExpr, arms: &[MirArm]) -> bool {
        let has = |p: &dyn Fn(&MirPattern) -> bool| arms.iter().any(|a| p(&a.pattern));
        if has(&|p| *p == MirPattern::Wildcard) {
            return true;
        }
        match &scrutinee.ty {
            MirType::Bool => has(&|p| *p == MirPattern::Bool(true)) && has(&|p| *p == MirPattern::Bool(false)),
            MirType::Choice(n) => self.mir.choices.get(n).is_some_and(|c| {
                c.variants.iter().all(|v| has(&|p| matches!(p, MirPattern::Variant { tag, .. } if *tag == v.tag)))
            }),
            _ => false,
        }
    }

    /// `true` if control never falls off the end of `body` as Swift sees it.
    // @sace-calls exhaustive
    fn ends(&self, body: &[MirStmt]) -> bool {
        match body.last() {
            Some(MirStmt::Return(_)) => true,
            Some(MirStmt::If { then_body, else_body, .. }) => self.ends(then_body) && self.ends(else_body),
            Some(MirStmt::Match { scrutinee, arms }) => self.exhaustive(scrutinee, arms) && arms.iter().all(|a| self.ends(&a.body)),
            _ => false,
        }
    }

    /// `switch` with one `case` per arm (`default: salTrap(4)` when not exhaustive: no arm
    /// matched a value the checker never lets through).
    // @sace-calls expr
    // @sace-calls local
    // @sace-calls block
    // @sace-calls exhaustive
    // @sace-calls type_ident
    pub(super) fn switch(&mut self, out: &mut String, scrutinee: &MirExpr, arms: &[MirArm], ind: usize) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        let _ = writeln!(out, "{pad}switch {} {{", self.expr(scrutinee)?);
        let choice = if let MirType::Choice(n) = &scrutinee.ty { self.mir.choices.get(n) } else { None };
        for arm in arms {
            let label = match &arm.pattern {
                MirPattern::Wildcard => "default".to_string(),
                MirPattern::Bool(b) => format!("case {b}"),
                MirPattern::Int(n) => format!("case {n}"),
                MirPattern::Variant { name, tag, bindings } => {
                    let v = choice.and_then(|c| c.variants.iter().find(|v| v.tag == *tag)).ok_or_else(|| unsupported(TARGET, format!("unknown variant `{name}`")))?;
                    let parts: Vec<String> = v.fields.iter().map(|f| match bindings.iter().find(|b| b.field == f.name) {
                        Some(b) => format!("{} {}", if self.mutated.contains(&b.local) { "var" } else { "let" }, self.local(&b.local)),
                        None => "_".to_string(),
                    }).collect();
                    let payload = if parts.is_empty() { String::new() } else { format!("({})", parts.join(", ")) };
                    format!("case .{}{payload}", type_ident(&v.name))
                }
            };
            let _ = writeln!(out, "{pad}{label}:");
            // A non-empty MIR arm can print nothing (a skipped `x = x`); Swift needs a statement.
            let before = out.len();
            self.block(out, &arm.body, ind + 4)?;
            if out.len() == before {
                let _ = writeln!(out, "{pad}    break");
            }
        }
        if !self.exhaustive(scrutinee, arms) {
            let _ = writeln!(out, "{pad}default:\n{pad}    salTrap({})", sal_mir::mir::TRAP_CONTRACT);
        }
        let _ = writeln!(out, "{pad}}}");
        Ok(())
    }
}

/// `public func name(_ p: T, _ q: inout U) -> R { .. }`; read / take parameters the body
/// mutates are rebound as `var`, and a body Swift cannot prove returns ends in a trap.
// @sace-calls new
// @sace-calls local
// @sace-calls param_sig
// @sace-calls type_ident
// @sace-calls swift_ty
// @sace-calls block
// @sace-calls ends
pub(super) fn emit_fn(out: &mut String, mir: &MirModule, f: &MirFunction) -> Result<(), EmitError> {
    let mut cx = FnCx::new(mir, f);
    let params: Result<Vec<String>, EmitError> = f.params.iter().map(|p| param_sig(&cx.local(&p.name), p)).collect();
    let _ = writeln!(out, "public func {}({}) -> {} {{", type_ident(&f.name), params?.join(", "), swift_ty(&f.ret)?);
    for p in f.params.iter().filter(|p| p.mode != ParamMode::Edit && cx.mutated.contains(&p.name)) {
        let _ = writeln!(out, "    var {0} = {0}", cx.local(&p.name));
    }
    cx.block(out, &f.body, 4)?;
    if f.ret != MirType::Unit && !cx.ends(&f.body) {
        out.push_str("    fatalError(\"SAL function ended without a return\")\n");
    }
    out.push_str("}\n\n");
    Ok(())
}
