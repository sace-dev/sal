//! C11 function printer over `SAL-MIR`: signatures (`edit` parameters and `read` records by
//! `restrict` pointer, arrays decayed), and every structured statement. `match` becomes a
//! `switch` with a trapping `default` (contract fault code 4) when no arm is a wildcard; a
//! `break` that would only leave that `switch` jumps to a label after its loop instead.
//! Unread locals, parameters, and bindings are cast to `(void)` so `-Wall -Wextra -Werror`
//! stays clean; a never-referenced local (`let _ = e`) is evaluated as a `(void)(e)` discard.

#![forbid(unsafe_code)]

use super::c_ops::{TARGET, c_decl, c_local, c_sizeof, c_type, c_zero, strip_outer_parens, trap};
use super::c_secret::param_scrubs;
use super::c_runtime::CUses;
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirParam, MirPattern, MirPlace, MirStmt, MirType};
use sal_core::ast::ParamMode;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Enclosing loops: `(label id, switch depth at entry, label used)`.
#[derive(Default)]
pub struct CLoops {
    pub stack: Vec<(usize, usize, bool)>,
    pub switch_depth: usize,
    pub next: usize,
}

/// Per-function printer state.
pub struct FnCx<'m> {
    pub m: &'m MirModule,
    /// Name of the function being printed (keys its `Secret` qualifiers).
    pub fname: &'m str,
    pub uses: &'m mut CUses,
    /// Parameters passed by pointer (`edit`, and `read` records): reads go through `*p` / `p->f`.
    pub ptrs: BTreeSet<&'m str>,
    /// Every C name declared in the function (fresh temporaries avoid them).
    pub names: BTreeSet<String>,
    /// Locals read by some expression or passed by address.
    pub reads: BTreeSet<&'m str>,
    /// Locals read, assigned, or passed by address anywhere.
    pub mentioned: BTreeSet<&'m str>,
    pub next_tmp: usize,
    pub loops: CLoops,
    /// `return` tail of a fault-flag trap: `""` or `" <zero value>"`.
    pub ret_tail: String,
    /// C result type (a scrubbed exit stages the returned value in a temporary of it).
    pub ret_ty: String,
    /// Scrubs of the by-value secret `read` parameter copies, run before every exit (`""` if none).
    pub exit_scrub: String,
    /// `--fault=flag`: scrubs of the secret locals in scope, run by every trap and fault poll.
    pub live: Vec<String>,
    /// While a secret value is built: scrubs of the `sal_tN` temporaries staging it.
    pub secret_temps: Option<Vec<String>>,
}

// @sace-calls scan_expr
fn scan_block<'m>(body: &'m [MirStmt], cx: &mut FnCx<'m>) {
    for stmt in body {
        let (exprs, blocks): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
            MirStmt::Let { name, value, .. } => {
                cx.names.insert(c_local(name));
                (vec![value], Vec::new())
            }
            MirStmt::Assign { place, value } | MirStmt::ArraySet { place, value, .. } => {
                cx.mentioned.insert(&place.local);
                let index = if let MirStmt::ArraySet { index, .. } = stmt { Some(index) } else { None };
                (index.into_iter().chain([value]).collect(), Vec::new())
            }
            MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body.as_slice(), else_body.as_slice()]),
            MirStmt::While { cond, body } => (vec![cond], vec![body.as_slice()]),
            MirStmt::ForRange { var, start, end, body, .. } => {
                cx.names.insert(c_local(var));
                (vec![start, end], vec![body.as_slice()])
            }
            MirStmt::Match { scrutinee, arms } => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        cx.names.extend(bindings.iter().map(|b| c_local(&b.local)));
                    }
                }
                (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect())
            }
            MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
            MirStmt::Drop(place) => {
                cx.mentioned.insert(&place.local);
                (Vec::new(), Vec::new())
            }
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) => (Vec::new(), Vec::new()),
        };
        for e in exprs {
            scan_expr(e, cx);
        }
        for b in blocks {
            scan_block(b, cx);
        }
    }
}

fn scan_expr<'m>(e: &'m MirExpr, cx: &mut FnCx<'m>) {
    let kids: Vec<&MirExpr> = match &e.kind {
        MirExprKind::Local(n) => {
            cx.reads.insert(n);
            cx.mentioned.insert(n);
            Vec::new()
        }
        MirExprKind::Field { base: a, .. } | MirExprKind::Unary { operand: a, .. } | MirExprKind::Cast(a) | MirExprKind::BitCount(_, a) | MirExprKind::OwnNew(a) | MirExprKind::Unbox { boxed: a, .. } | MirExprKind::DeepClone(a) => vec![&**a],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|arg| match arg {
            MirArg::Value(v) => Some(v),
            MirArg::Place(p) => {
                cx.reads.insert(&p.local);
                cx.mentioned.insert(&p.local);
                None
            }
        }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    for k in kids {
        scan_expr(k, cx);
    }
}

/// `(params)` of a function or extern: arrays decay (`const` when a `read` 1-D array: C11 has
/// no implicit `T (*)[M]` -> `const T (*)[M]` conversion), `edit` parameters and `read`
/// records are `restrict` pointers.
// @sace-calls c_decl
// @sace-calls c_local
// @sace-calls c_type
pub fn param_list(params: &[MirParam], uses: &mut CUses) -> Result<String, EmitError> {
    if params.is_empty() {
        return Ok("void".to_string());
    }
    let mut parts = Vec::with_capacity(params.len());
    for p in params {
        let name = c_local(&p.name);
        parts.push(match (&p.ty, p.mode) {
            (MirType::Array(elem, _), mode) => {
                let decl = c_decl(&p.ty, &name, uses)?;
                let flat = !matches!(**elem, MirType::Array(..));
                if mode == ParamMode::Read && flat && !decl.starts_with("const ") { format!("const {decl}") } else { decl }
            }
            (ty, mode) if uses.native_header && ty.is_aggregate() => {
                let qual = if mode == ParamMode::Edit { "" } else { "const " };
                format!("{qual}{} *restrict {name}", c_type(ty, uses)?)
            }
            (MirType::Bool, ParamMode::Read | ParamMode::Take) if uses.native_header => format!("int64_t {name}"),
            (ty, ParamMode::Edit) => format!("{} *restrict {name}", c_type(ty, uses)?),
            (ty @ MirType::Record(_), ParamMode::Read) => format!("const {} *restrict {name}", c_type(ty, uses)?),
            (ty, _) => format!("{} {name}", c_type(ty, uses)?),
        });
    }
    Ok(parts.join(", "))
}

/// `true` for a `Unit` value with nothing to evaluate (`Unit` itself, a `Unit` local or field).
pub fn unit_noop(e: &MirExpr) -> bool {
    e.ty == MirType::Unit && matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_) | MirExprKind::Field { .. })
}

/// Writes one pending setup chunk per line at `pad`.
pub fn flush(out: &mut String, pre: &mut Vec<String>, pad: &str) {
    for chunk in pre.drain(..) {
        for line in chunk.lines() {
            let _ = writeln!(out, "{pad}{line}");
        }
    }
}

/// The C definition of `f`.
// @sace-calls c_type
// @sace-calls c_zero
// @sace-calls fn_storage
// @sace-calls fn_symbol
// @sace-calls c_local
// @sace-calls param_list
// @sace-calls scan_block
// @sace-calls block
// @sace-calls param_scrubs
pub fn emit_fn(m: &MirModule, f: &MirFunction, uses: &mut CUses, out: &mut String) -> Result<(), EmitError> {
    if matches!(f.ret, MirType::Array(..)) {
        return Err(unsupported(TARGET, format!("function `{}` returning an Array", f.name)));
    }
    let ret = c_type(&f.ret, uses)?;
    let ret_tail = if f.ret == MirType::Unit { String::new() } else { format!(" {}", c_zero(&f.ret, uses)?) };
    let params = param_list(&f.params, uses)?;
    let ptrs = f.params.iter().filter(|p| !matches!(p.ty, MirType::Array(..)) && (p.mode == ParamMode::Edit || (p.mode == ParamMode::Read && matches!(p.ty, MirType::Record(_))))).map(|p| p.name.as_str()).collect();
    let exit_scrub = param_scrubs(m, f, uses);
    let mut cx = FnCx { m, fname: &f.name, uses, ptrs, names: f.params.iter().map(|p| c_local(&p.name)).collect(), reads: BTreeSet::new(), mentioned: BTreeSet::new(), next_tmp: 0, loops: CLoops::default(), ret_tail, ret_ty: ret.clone(), exit_scrub, live: Vec::new(), secret_temps: None };
    scan_block(&f.body, &mut cx);
    let _ = writeln!(out, "{}{ret} {}({params}) {{", cx.uses.fn_storage(f), cx.uses.fn_symbol(&f.name));
    for p in &f.params {
        let _ = writeln!(out, "    (void){};", c_local(&p.name));
    }
    cx.block(&f.body, 4, out)?;
    if !cx.exit_scrub.is_empty() && !matches!(f.body.last(), Some(MirStmt::Return(_))) {
        let _ = writeln!(out, "    {}", cx.exit_scrub.trim_end());
    }
    out.push_str("}\n\n");
    Ok(())
}

impl FnCx<'_> {
    /// A fresh `sal_tN` temporary name unused in this function.
    pub fn fresh(&mut self) -> String {
        loop {
            let name = format!("sal_t{}", self.next_tmp);
            self.next_tmp += 1;
            if self.names.insert(name.clone()) {
                return name;
            }
        }
    }

    /// The trap statement for `code` in this function (fault flag returns its zero value).
    // @sace-calls trap
    pub fn trap_stmt(&mut self, code: u8) -> String {
        let tail = self.ret_tail.clone();
        format!("{}{}{}", self.live.concat(), self.exit_scrub, trap(self.uses, code, &tail))
    }

    /// The statements of `body`; secret locals it declares leave the fault-exit scrubs after it.
    // @sace-calls stmt
    pub fn block(&mut self, body: &[MirStmt], ind: usize, out: &mut String) -> Result<(), EmitError> {
        let mark = self.live.len();
        let done = body.iter().try_for_each(|s| self.stmt(s, ind, out));
        self.live.truncate(mark);
        done
    }

    /// Renders `e` as a statement condition / value, flushing its setup first.
    // @sace-calls rv
    // @sace-calls flush
    pub fn value(&mut self, e: &MirExpr, out: &mut String, pad: &str) -> Result<String, EmitError> {
        let mut pre = Vec::new();
        let (v, _) = self.rv(e, &mut pre)?;
        flush(out, &mut pre, pad);
        Ok(v)
    }

    // @sace-calls value
    // @sace-calls let_stmt
    // @sace-calls assign
    // @sace-calls loop_stmt
    // @sace-calls jump
    // @sace-calls array_set
    // @sace-calls match_stmt
    // @sace-calls trap_stmt
    // @sace-calls strip_outer_parens
    // @sace-calls unit_noop
    // @sace-calls scrub_drop
    // @sace-calls return_value
    fn stmt(&mut self, s: &MirStmt, ind: usize, out: &mut String) -> Result<(), EmitError> {
        let pad = " ".repeat(ind);
        match s {
            MirStmt::Let { name, ty, value } => self.let_stmt(name, ty, value, &pad, out)?,
            MirStmt::Assign { place, value } => self.assign(place, value, &pad, out)?,
            MirStmt::If { cond, then_body, else_body } => {
                let c = self.value(cond, out, &pad)?;
                let _ = writeln!(out, "{pad}if ({}) {{", strip_outer_parens(&c));
                self.block(then_body, ind + 4, out)?;
                if !else_body.is_empty() {
                    let _ = writeln!(out, "{pad}}} else {{");
                    self.block(else_body, ind + 4, out)?;
                }
                let _ = writeln!(out, "{pad}}}");
            }
            MirStmt::While { .. } | MirStmt::ForRange { .. } => self.loop_stmt(s, ind, out)?,
            MirStmt::Break | MirStmt::Continue => self.jump(matches!(s, MirStmt::Break), &pad, out)?,
            MirStmt::ArraySet { place, index, value } => self.array_set(place, index, value, &pad, out)?,
            MirStmt::Match { scrutinee, arms } => self.match_stmt(scrutinee, arms, ind, out)?,
            MirStmt::TrapIf { cond, code } => {
                let c = self.value(cond, out, &pad)?;
                let t = self.trap_stmt(*code);
                let _ = writeln!(out, "{pad}if ({}) {{ {t} }}", strip_outer_parens(&c));
            }
            MirStmt::Return(None) => {
                let _ = writeln!(out, "{pad}{}return;", self.exit_scrub);
            }
            MirStmt::Return(Some(e)) if e.ty == MirType::Unit => {
                if !unit_noop(e) {
                    let v = self.value(e, out, &pad)?;
                    let _ = writeln!(out, "{pad}{v};");
                }
                let _ = writeln!(out, "{pad}{}return;", self.exit_scrub);
            }
            MirStmt::Return(Some(e)) => self.return_value(e, &pad, out)?,
            MirStmt::Expr(e) if unit_noop(e) => {}
            MirStmt::Expr(e) => {
                let v = self.value(e, out, &pad)?;
                let line = if e.ty == MirType::Unit { format!("{v};") } else { format!("(void)({v});") };
                let _ = writeln!(out, "{pad}{line}");
            }
            MirStmt::Drop(place) => self.scrub_drop(place, &pad, out)?,
        }
        Ok(())
    }

    // @sace-calls drop_scrub
    // @sace-calls calls_runtime
    // @sace-calls zero_place
    /// Secret `Drop`: zero the whole dead stack value. `Own` releases and secret `String` /
    /// `Bytes` buffers need the SAL heap runtime, which C11 does not link, so they stay rejected.
    fn scrub_drop(&mut self, place: &MirPlace, pad: &str, out: &mut String) -> Result<(), EmitError> {
        match sal_mir::mir::secret_scrub::drop_scrub(self.m, self.fname, place) {
            Some(_) if self.m.needs_drop(&place.ty) => return Err(unsupported(TARGET, "Own<T> drops")),
            Some(plan) if plan.calls_runtime() => return Err(unsupported(TARGET, "`Secret` String / Bytes buffers")),
            Some(_) => {}
            None => return Err(unsupported(TARGET, "Own<T> drops")),
        }
        let line = self.zero_place(place)?;
        let _ = writeln!(out, "{pad}{line}");
        Ok(())
    }

    /// `let`: arrays are declared then filled (`memcpy` / `memset`); a never-referenced local is
    /// a `(void)(value)` discard; an unread one is cast to `(void)` after its declaration.
    // @sace-calls value
    // @sace-calls c_local
    // @sace-calls c_decl
    // @sace-calls unit_noop
    // @sace-calls note_secret_local
    // @sace-calls is_secret_local
    // @sace-calls scrub_secret_temps
    fn let_stmt(&mut self, name: &str, ty: &MirType, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        let zero = matches!(value.kind, MirExprKind::Zero);
        self.secret_temps = self.is_secret_local(name, ty).then(Vec::new);
        if *ty == MirType::Unit || !self.mentioned.contains(name) {
            if !unit_noop(value) {
                let v = self.value(value, out, pad)?;
                let line = if *ty == MirType::Unit { format!("{v};") } else { format!("(void)({v});") };
                let _ = writeln!(out, "{pad}{line}");
            }
            self.scrub_secret_temps(pad, out);
            return Ok(());
        }
        let cname = c_local(name);
        let decl = c_decl(ty, &cname, self.uses)?;
        let line = match (ty, zero) {
            (MirType::Array(..), true) => format!("{decl}; memset({cname}, 0, sizeof({cname}));"),
            (MirType::Array(..), false) => format!("{decl}; memcpy({cname}, {}, sizeof({cname}));", self.value(value, out, pad)?),
            _ => format!("{decl} = {};", self.value(value, out, pad)?),
        };
        self.uses.uses_memcpy |= matches!(ty, MirType::Array(..));
        let unread = if self.reads.contains(name) { String::new() } else { format!(" (void){cname};") };
        let _ = writeln!(out, "{pad}{line}{unread}");
        self.scrub_secret_temps(pad, out);
        self.note_secret_local(name, ty)
    }

    // @sace-calls value
    // @sace-calls place_str
    // @sace-calls c_sizeof
    fn assign(&mut self, place: &sal_mir::mir::MirPlace, value: &MirExpr, pad: &str, out: &mut String) -> Result<(), EmitError> {
        // @sace-calls unit_noop
        if place.ty == MirType::Unit {
            if !unit_noop(value) {
                let rhs = self.value(value, out, pad)?;
                let _ = writeln!(out, "{pad}{rhs};");
            }
            return Ok(());
        }
        let rhs = self.value(value, out, pad)?;
        let lhs = self.place_str(place);
        if matches!(place.ty, MirType::Array(..)) {
            self.uses.uses_memcpy = true;
            let size = c_sizeof(&place.ty, self.uses)?;
            let _ = writeln!(out, "{pad}memmove({lhs}, {rhs}, {size});");
        } else {
            let _ = writeln!(out, "{pad}{lhs} = {rhs};");
        }
        Ok(())
    }
}
