//! Canonical `FIR` printer: an indented s-expression form whose bytes depend only on the
//! function's semantics. Local variables are alpha-normalized (`v0`, `v1`, ... in binding
//! order; MIR name hints are never printed), records / choices reachable from the function are
//! appended in name order, and nothing depends on addresses or hash-map order, so
//! `SHA-256(print_fir_fn(..))` is a stable proof-cache key component.

use super::{FirArm, FirBind, FirExpr, FirFn, FirLit, FirModule, FirPattern, FirPrim, FirType, FirVar};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

struct Printer {
    out: String,
    names: BTreeMap<FirVar, u32>,
}

/// Canonical text of `f` followed by every record / choice it reaches in `module`.
// @sace-calls fir_print_fn_body
// @sace-calls fir_print_types
#[must_use]
pub fn print_fir_fn(module: &FirModule, f: &FirFn) -> String {
    let mut p = Printer { out: String::new(), names: BTreeMap::new() };
    p.fir_print_fn_body(f);
    let mut roots = vec![f.ret.clone()];
    roots.extend(f.params.iter().map(|x| x.bind.ty.clone()));
    fir_collect_types(f, &mut roots);
    p.fir_print_types(module, roots);
    p.out
}

/// Canonical text of every function, then every law (`(law <proof>)` + its clause shell), of
/// `module`, in order.
// @sace-calls print_fir_fn
// @sace-calls as_fn_shell
#[must_use]
pub fn print_fir_module(module: &FirModule) -> String {
    let laws = module.laws.iter().map(|l| format!("(law {:?})\n{}", l.proof, print_fir_fn(module, &l.as_fn_shell())));
    module.functions.iter().map(|f| print_fir_fn(module, f)).chain(laws).collect::<Vec<_>>().join("\n")
}

fn fir_ty(t: &FirType) -> String {
    match t {
        FirType::Unit => "Unit".to_string(),
        FirType::Bool => "Bool".to_string(),
        FirType::Int(w) => format!("{w:?}"),
        FirType::Record(n) => format!("record:{n}"),
        FirType::Choice(n) => format!("choice:{n}"),
        FirType::Array(e, n) => format!("(Array {} {n})", fir_ty(e)),
        FirType::Slice(e) => format!("(Slice {})", fir_ty(e)),
        FirType::Tuple(ts) => format!("(Tuple{})", ts.iter().map(|t| format!(" {}", fir_ty(t))).collect::<String>()),
    }
}

fn fir_prim_name(op: FirPrim) -> String {
    match op {
        FirPrim::Cast { from, to } => format!("cast.{from:?}.{to:?}"),
        FirPrim::CastOk { from, to } => format!("cast-ok.{from:?}.{to:?}"),
        FirPrim::Cmp(c, Some(w)) => format!("{c:?}.{w:?}").to_lowercase(),
        FirPrim::Cmp(c, None) => format!("{c:?}.bool").to_lowercase(),
        FirPrim::IndexOk(n) => format!("index-ok.{n}"),
        other => {
            let dbg = format!("{other:?}");
            match dbg.split_once('(') {
                Some((name, rest)) => format!("{name}.{}", rest.trim_end_matches(')')).to_lowercase(),
                None => dbg.to_lowercase(),
            }
        }
    }
}

impl Printer {
    fn nl(&mut self, depth: usize) {
        self.out.push('\n');
        self.out.push_str(&"  ".repeat(depth));
    }

    fn bind(&mut self, b: &FirBind) -> String {
        let next = u32::try_from(self.names.len()).unwrap_or(u32::MAX);
        let id = *self.names.entry(b.var).or_insert(next);
        format!("(v{id} {})", fir_ty(&b.ty))
    }

    fn var(&self, v: FirVar) -> String {
        self.names.get(&v).map_or_else(|| format!("v?{}", v.0), |id| format!("v{id}"))
    }

    // @sace-calls nl
    // @sace-calls bind
    // @sace-calls fir_print_expr
    fn fir_print_fn_body(&mut self, f: &FirFn) {
        let _ = write!(self.out, "(fn {}", f.name);
        self.nl(1);
        self.out.push_str("(params");
        for p in &f.params {
            let b = self.bind(&p.bind);
            let _ = write!(self.out, " {}{b}", if p.edit { "edit:" } else { "" });
        }
        let _ = write!(self.out, ") (ret {})", fir_ty(&f.ret));
        for (tag, clauses) in [("requires", &f.requires), ("ensures", &f.ensures)] {
            for c in clauses {
                self.nl(1);
                let site = c.site.map_or_else(String::new, |s| format!(" s{}", s.0));
                let _ = write!(self.out, "({tag} {}{site} (params", c.index);
                for b in &c.params {
                    let b = self.bind(b);
                    let _ = write!(self.out, " {b}");
                }
                self.out.push(')');
                self.nl(2);
                self.fir_print_expr(&c.body, 2);
                self.out.push(')');
            }
        }
        self.nl(1);
        self.out.push_str("(sites");
        for s in &f.sites {
            let callee = s.callee.as_ref().map_or_else(String::new, |(c, i)| format!(" {c}#{i}"));
            let _ = write!(self.out, " (s{} {:?} {:?}{callee})", s.id.0, s.kind, s.part);
        }
        self.out.push(')');
        self.nl(1);
        self.out.push_str("(body");
        self.nl(2);
        self.fir_print_expr(&f.body, 2);
        self.out.push_str("))\n");
    }

    // @sace-calls fir_print_expr
    fn print_iteration(&mut self, e: &FirExpr, depth: usize) {
        let (state, init, invariants, body) = match e {
            FirExpr::Forall { var, lo, hi, body } | FirExpr::Exists { var, lo, hi, body } => {
                let op = if matches!(e, FirExpr::Forall { .. }) { "forall" } else { "exists" };
                let v = self.bind(var);
                let _ = write!(self.out, "({op} {v}");
                for x in [lo, hi, body] {
                    self.out.push(' ');
                    self.fir_print_expr(x, depth + 1);
                }
                self.out.push(')');
                return;
            }
            FirExpr::ForRange { var, start, end, invariants, state, init, body, .. } => {
                let v = self.bind(var);
                let _ = write!(self.out, "(for {v} ");
                self.fir_print_expr(start, depth + 1);
                self.out.push(' ');
                self.fir_print_expr(end, depth + 1);
                (state, init, invariants, body)
            }
            FirExpr::While { state, init, invariants, body, .. } => {
                self.out.push_str("(while");
                (state, init, invariants, body)
            }
            _ => return,
        };
        self.out.push_str(" (state");
        for (s, i) in state.iter().zip(init) {
            let s = self.bind(s);
            let _ = write!(self.out, " ({s} ");
            self.fir_print_expr(i, depth + 1);
            self.out.push(')');
        }
        self.out.push(')');
        for inv in invariants {
            self.out.push_str(" (invariant ");
            self.fir_print_expr(inv, depth + 1);
            self.out.push(')');
        }
        if let FirExpr::While { cond, decreases, .. } = e {
            self.out.push(' ');
            self.fir_print_expr(cond, depth + 1);
            if let Some(x) = decreases {
                self.out.push_str(" (decreases ");
                self.fir_print_expr(x, depth + 1);
                self.out.push(')');
            }
        }
        self.nl(depth + 1);
        self.fir_print_expr(body, depth + 1);
        self.out.push(')');
    }

    fn atom_list(&mut self, args: &[FirExpr], depth: usize) {
        for a in args {
            self.out.push(' ');
            self.fir_print_expr(a, depth + 1);
        }
    }

    // @sace-calls bind
    // @sace-calls var
    // @sace-calls nl
    // @sace-calls atom_list
    // @sace-calls fir_print_arm
    #[allow(clippy::too_many_lines)]
    fn fir_print_expr(&mut self, e: &FirExpr, depth: usize) {
        match e {
            FirExpr::Lit(FirLit::Unit) => self.out.push_str("unit"),
            FirExpr::Lit(FirLit::Bool(b)) => self.out.push_str(if *b { "true" } else { "false" }),
            FirExpr::Lit(FirLit::Int(n, w)) => {
                let _ = write!(self.out, "{n}:{w:?}");
            }
            FirExpr::Var(v) => self.out.push_str(&self.var(*v)),
            FirExpr::Default(t) => {
                let _ = write!(self.out, "(default {})", fir_ty(t));
            }
            FirExpr::Let { binds, value, body } => {
                let names: Vec<String> = binds.iter().map(|b| self.bind(b)).collect();
                let _ = write!(self.out, "(let ({}) ", names.join(" "));
                self.fir_print_expr(value, depth + 1);
                self.nl(depth);
                self.fir_print_expr(body, depth);
                self.out.push(')');
            }
            FirExpr::Ite { cond, then_e, else_e } => {
                self.out.push_str("(if ");
                self.fir_print_expr(cond, depth + 1);
                self.nl(depth + 1);
                self.fir_print_expr(then_e, depth + 1);
                self.nl(depth + 1);
                self.fir_print_expr(else_e, depth + 1);
                self.out.push(')');
            }
            FirExpr::Match { scrutinee, arms } => {
                self.out.push_str("(match ");
                self.fir_print_expr(scrutinee, depth + 1);
                for arm in arms {
                    self.nl(depth + 1);
                    self.fir_print_arm(arm, depth + 1);
                }
                self.out.push(')');
            }
            FirExpr::Call { callee, args } => {
                let _ = write!(self.out, "(call {callee}");
                self.atom_list(args, depth);
                self.out.push(')');
            }
            FirExpr::Requires { callee, clause, args } => {
                let _ = write!(self.out, "(requires {callee}#{clause}");
                self.atom_list(args, depth);
                self.out.push(')');
            }
            FirExpr::Ctor { ty, variant, fields } => {
                let v = variant.as_ref().map_or_else(String::new, |(n, t)| format!(".{n}#{t}"));
                let _ = write!(self.out, "(ctor {}{v}", fir_ty(ty));
                for (name, value) in fields {
                    let _ = write!(self.out, " ({name} ");
                    self.fir_print_expr(value, depth + 1);
                    self.out.push(')');
                }
                self.out.push(')');
            }
            FirExpr::Field { base, field } => {
                self.out.push_str("(field ");
                self.fir_print_expr(base, depth + 1);
                let _ = write!(self.out, " {field})");
            }
            FirExpr::With { base, field, value } => {
                self.out.push_str("(with ");
                self.fir_print_expr(base, depth + 1);
                let _ = write!(self.out, " {field} ");
                self.fir_print_expr(value, depth + 1);
                self.out.push(')');
            }
            FirExpr::Tuple(xs) | FirExpr::Array(xs) => {
                self.out.push_str(if matches!(e, FirExpr::Tuple(_)) { "(tuple" } else { "(array" });
                self.atom_list(xs, depth);
                self.out.push(')');
            }
            FirExpr::Prim { op, args } => {
                let _ = write!(self.out, "({}", fir_prim_name(*op));
                self.atom_list(args, depth);
                self.out.push(')');
            }
            FirExpr::Check { site, cond, fault, then } => {
                let _ = write!(self.out, "(check s{} {fault:?} ", site.0);
                self.fir_print_expr(cond, depth + 1);
                self.nl(depth);
                self.fir_print_expr(then, depth);
                self.out.push(')');
            }
            // @sace-calls print_iteration
            FirExpr::ForRange { .. } | FirExpr::While { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. } => self.print_iteration(e, depth),
            FirExpr::Ret(v) => {
                self.out.push_str("(ret ");
                self.fir_print_expr(v, depth + 1);
                self.out.push(')');
            }
        }
    }

    // @sace-calls nl
    // @sace-calls bind
    // @sace-calls fir_print_expr
    fn fir_print_arm(&mut self, arm: &FirArm, depth: usize) {
        match &arm.pattern {
            FirPattern::Wildcard => self.out.push_str("(case _"),
            FirPattern::Int(n) => {
                let _ = write!(self.out, "(case {n}");
            }
            FirPattern::Bool(b) => {
                let _ = write!(self.out, "(case {b}");
            }
            FirPattern::Variant { name, tag, binds } => {
                let _ = write!(self.out, "(case {name}#{tag}");
                for (field, b) in binds {
                    let b = self.bind(b);
                    let _ = write!(self.out, " ({field} {b})");
                }
            }
        }
        self.nl(depth + 1);
        self.fir_print_expr(&arm.body, depth + 1);
        self.out.push(')');
    }

    /// Appends every record / choice reachable from `roots`, in name order.
    fn fir_print_types(&mut self, module: &FirModule, mut roots: Vec<FirType>) {
        let mut seen = BTreeSet::new();
        while let Some(t) = roots.pop() {
            match t {
                FirType::Record(n) | FirType::Choice(n) if seen.insert(n.clone()) => {
                    if let Some(r) = module.records.get(&n) {
                        roots.extend(r.fields.iter().map(|(_, t)| t.clone()));
                    }
                    if let Some(c) = module.choices.get(&n) {
                        roots.extend(c.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t.clone())));
                    }
                }
                FirType::Array(e, _) | FirType::Slice(e) => roots.push(*e),
                FirType::Tuple(ts) => roots.extend(ts),
                _ => {}
            }
        }
        for n in seen {
            if let Some(r) = module.records.get(&n) {
                let fields: String = r.fields.iter().map(|(f, t)| format!(" ({f} {})", fir_ty(t))).collect();
                let _ = writeln!(self.out, "(record {n}{fields})");
            } else if let Some(c) = module.choices.get(&n) {
                let _ = write!(self.out, "(choice {n}");
                for v in &c.variants {
                    let fields: String = v.fields.iter().map(|(f, t)| format!(" ({f} {})", fir_ty(t))).collect();
                    let _ = write!(self.out, " ({}#{}{fields})", v.name, v.tag);
                }
                self.out.push_str(")\n");
            } else {
                let _ = writeln!(self.out, "(missing-type {n})");
            }
        }
    }
}

// @sace-calls var
/// Every type mentioned by binders, constructors and defaults inside `f` (clauses included).
pub(super) fn fir_collect_types(f: &FirFn, out: &mut Vec<FirType>) {
    let mut stack: Vec<&FirExpr> = vec![&f.body];
    for c in f.requires.iter().chain(&f.ensures) {
        out.extend(c.params.iter().map(|b| b.ty.clone()));
        stack.push(&c.body);
    }
    while let Some(e) = stack.pop() {
        match e {
            FirExpr::Default(t) => out.push(t.clone()),
            FirExpr::Let { binds, value, body } => {
                out.extend(binds.iter().map(|b| b.ty.clone()));
                stack.extend([value.as_ref(), body.as_ref()]);
            }
            FirExpr::Ite { cond, then_e, else_e } => stack.extend([cond.as_ref(), then_e.as_ref(), else_e.as_ref()]),
            FirExpr::Match { scrutinee, arms } => {
                stack.push(scrutinee);
                for a in arms {
                    if let FirPattern::Variant { binds, .. } = &a.pattern {
                        out.extend(binds.iter().map(|(_, b)| b.ty.clone()));
                    }
                    stack.push(&a.body);
                }
            }
            FirExpr::Ctor { ty, fields, .. } => {
                out.push(ty.clone());
                stack.extend(fields.iter().map(|(_, v)| v));
            }
            FirExpr::Field { base, .. } | FirExpr::Ret(base) => stack.push(base),
            FirExpr::With { base, value, .. } => stack.extend([base.as_ref(), value.as_ref()]),
            FirExpr::Check { cond, then, .. } => stack.extend([cond.as_ref(), then.as_ref()]),
            FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Tuple(args) | FirExpr::Array(args) | FirExpr::Prim { args, .. } => {
                stack.extend(args);
            }
            FirExpr::Forall { var, lo, hi, body } | FirExpr::Exists { var, lo, hi, body } => {
                out.push(var.ty.clone());
                stack.extend([lo.as_ref(), hi.as_ref(), body.as_ref()]);
            }
            FirExpr::While { cond, invariants, decreases, body, state, init, .. } => {
                out.extend(state.iter().map(|b| b.ty.clone()));
                stack.extend([cond.as_ref(), body.as_ref()]);
                stack.extend(invariants);
                stack.extend(decreases.as_deref());
                stack.extend(init);
            }
            FirExpr::ForRange { var, start, end, state, init, body, invariants, .. } => {
                stack.extend(invariants);
                out.push(var.ty.clone());
                out.extend(state.iter().map(|b| b.ty.clone()));
                stack.extend([start.as_ref(), end.as_ref(), body.as_ref()]);
                stack.extend(init);
            }
            FirExpr::Lit(_) | FirExpr::Var(_) => {}
        }
    }
}
