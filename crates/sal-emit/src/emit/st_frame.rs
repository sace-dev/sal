//! Structured Text variable frames: every `SAL-MIR` parameter / local gets one unique,
//! case-insensitively distinct ST name. Source names keep their spelling (IEC keywords escaped
//! as `sal_<name>`; collisions and the emitter's reserved `SAL_*` names fail closed); contract
//! results become `SAL_RES`, `old(...)` snapshots `SAL_OLD_<n>`, and other synthetic locals
//! (`x.1`, `$t`) a fresh sanitized name.

#![forbid(unsafe_code)]

use super::st_checked::{StGlobals, TARGET, st_ident, st_register_unique, st_reserved, st_sanitize, st_type};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirStmt, MirType, TRAP_CONTRACT};
use sal_core::ast::ParamMode;
use std::collections::{BTreeMap, BTreeSet};

/// The direct sub-expressions of `e`.
pub fn children(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![&**x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
    }
}

/// Visits `body` and every nested block (pre-order).
fn each_block<'a>(body: &'a [MirStmt], visit: &mut dyn FnMut(&'a [MirStmt])) {
    visit(body);
    for s in body {
        match s {
            MirStmt::If { then_body, else_body, .. } => {
                each_block(then_body, visit);
                each_block(else_body, visit);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => each_block(body, visit),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|arm| each_block(&arm.body, visit)),
            _ => {}
        }
    }
}

/// The expressions a statement evaluates itself (nested blocks excluded).
fn stmt_exprs(s: &MirStmt) -> Vec<&MirExpr> {
    match s {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::If { cond: e, .. } | MirStmt::While { cond: e, .. } | MirStmt::Match { scrutinee: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Return(Some(e)) | MirStmt::Expr(e) => vec![e],
        MirStmt::ForRange { start, end, .. } => vec![start, end],
        MirStmt::ArraySet { index, value, .. } => vec![index, value],
        MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => Vec::new(),
    }
}

// @sace-calls children
fn expr_calls<'a>(e: &'a MirExpr, out: &mut BTreeSet<&'a str>) {
    if let MirExprKind::Call { callee, .. } = &e.kind {
        out.insert(callee.as_str());
    }
    children(e).into_iter().for_each(|c| expr_calls(c, out));
}

/// Every function `f` calls directly.
// @sace-calls each_block
// @sace-calls stmt_exprs
// @sace-calls expr_calls
pub fn fn_callees(f: &MirFunction) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    each_block(&f.body, &mut |b| b.iter().flat_map(stmt_exprs).for_each(|e| expr_calls(e, &mut out)));
    out
}

/// Locals bound only to carry a checked `ensures` result: `let r = v`, then contract `TrapIf`s,
/// then `return r` in the same block.
// @sace-calls each_block
fn result_locals(f: &MirFunction) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    each_block(&f.body, &mut |block| {
        for (i, s) in block.iter().enumerate() {
            let MirStmt::Let { name, ty, .. } = s else { continue };
            let rest = &block[i + 1..];
            let Some(end) = rest.iter().position(|s| matches!(s, MirStmt::Return(_))) else { continue };
            let checked = rest[..end].iter().any(|s| matches!(s, MirStmt::TrapIf { code: TRAP_CONTRACT, .. }));
            let returned = matches!(&rest[end], MirStmt::Return(Some(MirExpr { kind: MirExprKind::Local(n), .. })) if n == name);
            if checked && returned && *ty != MirType::Unit {
                out.insert(name.as_str());
            }
        }
    });
    out
}

/// `(st name, st type)` declarations of one `FUNCTION`, plus the local -> ST name map.
pub struct StFrame {
    pub names: BTreeMap<String, String>,
    pub inputs: Vec<(String, String)>,
    pub inouts: Vec<(String, String)>,
    pub locals: Vec<(String, String)>,
}

/// A source name: rejects the emitter's reserved names, then registers it case-insensitively.
/// A name with `__` (IEC forbids it), such as the monomorphizer's `__sal_k1_0` capture
/// parameter, is sanitized first; a clash with the sanitized spelling is still rejected.
// @sace-calls st_reserved
// @sace-calls st_register_unique
fn source_name(seen: &mut BTreeSet<String>, raw: &str, kind: &str) -> Result<String, EmitError> {
    let name = if raw.contains("__") { st_sanitize(raw) } else { raw.to_string() };
    if st_reserved(raw) || st_reserved(&name) {
        return Err(unsupported(TARGET, format!("reserved ST name `{raw}`")));
    }
    st_register_unique(seen, &name, kind)
}

/// A fresh name for a synthetic local: its sanitized spelling, suffixed until unused.
// @sace-calls st_ident
// @sace-calls st_sanitize
// @sace-calls st_reserved
fn fresh_name(seen: &mut BTreeSet<String>, raw: &str) -> String {
    let base = st_ident(&st_sanitize(&raw.replace('$', "sal_")));
    let mut n = 0u32;
    loop {
        let name = if n == 0 { base.clone() } else { format!("{base}_{n}") };
        if !st_reserved(&name) && seen.insert(name.to_ascii_uppercase()) {
            return name;
        }
        n += 1;
    }
}

impl StFrame {
    /// Names and declares `f`'s parameters and locals (source names first, so a synthetic
    /// name can never take a source name's spelling).
    // @sace-calls each_block
    // @sace-calls result_locals
    // @sace-calls source_name
    // @sace-calls fresh_name
    // @sace-calls st_type
    // @sace-calls st_reserved
    pub fn frame(f: &MirFunction, fn_var: &str, g: &StGlobals) -> Result<Self, EmitError> {
        if st_reserved(&f.name) {
            return Err(unsupported(TARGET, format!("reserved ST name `{}`", f.name)));
        }
        let mut seen = BTreeSet::from([fn_var.to_ascii_uppercase()]);
        let mut frame = Self { names: BTreeMap::new(), inputs: Vec::new(), inouts: Vec::new(), locals: Vec::new() };
        for p in &f.params {
            let name = source_name(&mut seen, &p.name, "parameter")?;
            let decl = (name.clone(), st_type(&p.ty, g)?);
            if p.mode == ParamMode::Edit { frame.inouts.push(decl) } else { frame.inputs.push(decl) }
            frame.names.insert(p.name.clone(), name);
        }
        let mut decls: Vec<(&str, &MirType)> = Vec::new();
        each_block(&f.body, &mut |b| {
            for s in b {
                match s {
                    MirStmt::Let { name, ty, .. } | MirStmt::ForRange { var: name, ty, .. } if *ty != MirType::Unit => decls.push((name, ty)),
                    _ => {}
                }
            }
        });
        let results = result_locals(f);
        let mut contract = false;
        each_block(&f.body, &mut |b| contract |= b.iter().any(|s| matches!(s, MirStmt::TrapIf { code: TRAP_CONTRACT, .. })));
        let is_old = |name: &str| contract && (name == "old" || name.strip_prefix("old.").is_some_and(|n| n.parse::<u32>().is_ok()));
        let top: BTreeSet<&str> = f.body.iter().filter_map(|s| if let MirStmt::Let { name, .. } = s { Some(name.as_str()) } else { None }).collect();
        let synthetic = |name: &str| name.contains(['.', '$']) || results.contains(name) || (is_old(name) && top.contains(name));
        for &(name, ty) in decls.iter().filter(|(n, _)| !synthetic(n)) {
            let st = source_name(&mut seen, name, "local")?;
            frame.locals.push((st.clone(), st_type(ty, g)?));
            frame.names.insert(name.to_string(), st);
        }
        let mut olds = 0;
        for &(name, ty) in decls.iter().filter(|(n, _)| synthetic(n)) {
            let st = if results.contains(name) {
                "SAL_RES".to_string()
            } else if is_old(name) && top.contains(name) {
                olds += 1;
                format!("SAL_OLD_{}", olds - 1)
            } else {
                fresh_name(&mut seen, name)
            };
            if !frame.locals.iter().any(|(n, _)| *n == st) {
                frame.locals.push((st.clone(), st_type(ty, g)?));
            }
            frame.names.insert(name.to_string(), st);
        }
        Ok(frame)
    }
}
