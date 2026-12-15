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
use std::fmt::Write as _;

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

/// `true` for a valid IEC identifier spelling: no `__` and no trailing `_`.
fn st_valid_spelling(raw: &str) -> bool {
    !raw.contains("__") && !raw.ends_with('_')
}

/// A record field's ST name: its sanitized spelling (when not a valid IEC identifier), escaped.
// @sace-calls st_valid_spelling
// @sace-calls st_sanitize
// @sace-calls st_ident
pub fn st_field(raw: &str) -> String {
    if st_valid_spelling(raw) { st_ident(raw) } else { st_ident(&st_sanitize(raw)) }
}

/// `true` (upper-cased `name`) for a MatIEC standard-library POU a variable may not be named
/// after: its function blocks and the typed / conversion standard functions (`ADD_LINT`,
/// `INT_TO_DINT`); the generic ones are IEC keywords already escaped by `st_ident`.
fn st_matiec_pou(upper: &str) -> bool {
    const FBS: &[&str] = &[
        "CTD_DINT", "CTD_LINT", "CTD_UDINT", "CTD_ULINT", "CTUD_DINT", "CTUD_LINT", "CTUD_UDINT", "CTUD_ULINT", "CTU_DINT",
        "CTU_LINT", "CTU_UDINT", "CTU_ULINT", "DERIVATIVE", "DIVTIME", "HYSTERESIS", "INTEGRAL", "MULTIME", "PID", "RAMP", "RTC", "SEMA",
    ];
    const OPS: &[&str] = &[
        "ABS", "ACOS", "ADD", "AND", "ASIN", "ATAN", "COS", "DIV", "DIVTIME", "EQ", "EXP", "GE", "GT", "LE", "LIMIT", "LN",
        "LOG", "LT", "MAX", "MIN", "MOD", "MOVE", "MUL", "MULTIME", "MUX", "NE", "NOT", "OR", "SEL", "SIN", "SQRT", "SUB", "TAN", "XOR",
    ];
    const SEGS: &[&str] = &[
        "BOOL", "BYTE", "WORD", "DWORD", "LWORD", "SINT", "INT", "DINT", "LINT", "USINT", "UINT", "UDINT", "ULINT", "REAL",
        "LREAL", "TIME", "DATE", "TOD", "DT", "STRING", "BCD", "TO", "AND", "OF", "DAY",
    ];
    let segs: Vec<&str> = upper.split('_').collect();
    let typed = segs.len() > 1 && segs[1..].iter().all(|s| SEGS.contains(s));
    FBS.contains(&upper) || (typed && (OPS.contains(&segs[0]) || (SEGS.contains(&segs[0]) && segs.contains(&"TO"))))
}

impl StGlobals {
    /// The enumerator of `choice`'s variant `tag`.
    pub fn variant_name(&self, choice: &str, tag: i64) -> Result<&str, EmitError> {
        let found = self.variants.get(choice).and_then(|v| v.get(&tag));
        found.map(String::as_str).ok_or_else(|| unsupported(TARGET, format!("variant {tag} of `{choice}`")))
    }

    /// `true` when a variable named `name` would clash (case-insensitively) with a module-scope
    /// ST name or a MatIEC library POU: IEC variables share one namespace with them, so such a
    /// local silently captures an enumerator or makes `iec2c` reject the declaration.
    // @sace-calls st_matiec_pou
    pub fn is_taken(&self, name: &str) -> bool {
        let upper = name.to_ascii_uppercase();
        self.taken.contains(&upper) || st_matiec_pou(&upper)
    }

    /// The named `ARRAY[0..size-1] OF elem` type (`SAL_ARR_<size>_<elem>`), declared once: IEC
    /// 61131-3 (and MatIEC) only pass arrays between POUs, store them in a `STRUCT`, or nest them
    /// through a named data type.
    pub fn array_type(&self, elem: &str, size: usize) -> String {
        let name = format!("SAL_ARR_{size}_{elem}");
        let (mut names, mut pending) = self.arrays.take();
        if names.insert(name.clone()) {
            let _ = writeln!(pending, "TYPE {name} : ARRAY[0..{}] OF {elem};\nEND_TYPE\n", size.saturating_sub(1));
        }
        self.arrays.set((names, pending));
        name
    }

    /// The array `TYPE` declarations registered since the last call.
    pub fn take_array_decls(&self) -> String {
        let (names, pending) = self.arrays.take();
        self.arrays.set((names, String::new()));
        pending
    }
}

/// A source name's ST spelling when it can be kept (an IEC keyword is escaped as `sal_<name>`),
/// or `None` when it must be renamed: an invalid IEC spelling (`x_`, `a__b`) or a clash with a
/// module-scope name ([`StGlobals::is_taken`]). The emitter's reserved names are rejected.
// @sace-calls st_reserved
// @sace-calls st_valid_spelling
// @sace-calls is_taken
fn kept_name(raw: &str, g: &StGlobals) -> Result<Option<String>, EmitError> {
    if st_reserved(raw) || st_reserved(&st_sanitize(raw)) {
        return Err(unsupported(TARGET, format!("reserved ST name `{raw}`")));
    }
    let name = st_ident(raw);
    Ok((st_valid_spelling(raw) && !g.is_taken(&name)).then_some(name))
}

/// A fresh name for a synthetic or renamed local: its sanitized spelling, suffixed until it is
/// unused in the frame and clashes with no module-scope name.
// @sace-calls st_ident
// @sace-calls st_sanitize
// @sace-calls st_reserved
// @sace-calls is_taken
fn fresh_name(seen: &mut BTreeSet<String>, raw: &str, g: &StGlobals) -> String {
    let base = st_ident(&st_sanitize(&raw.replace('$', "sal_")));
    let mut n = 0u32;
    loop {
        let name = if n == 0 { base.clone() } else { format!("{base}_{n}") };
        if !st_reserved(&name) && !g.is_taken(&name) && seen.insert(name.to_ascii_uppercase()) {
            return name;
        }
        n += 1;
    }
}

impl StFrame {
    /// Names and declares `f`'s parameters and locals: kept source names first (two of them
    /// clashing case-insensitively is rejected), then renamed source names, then synthetic ones,
    /// so a generated name never takes a kept name's spelling. By-value `Array` parameters are
    /// `VAR_IN_OUT` (MatIEC miscompiles array `VAR_INPUT`s); callers pass a fresh copy.
    // @sace-calls each_block
    // @sace-calls result_locals
    // @sace-calls kept_name
    // @sace-calls fresh_name
    // @sace-calls st_type
    // @sace-calls st_reserved
    // @sace-calls st_register_unique
    pub fn frame(f: &MirFunction, fn_var: &str, g: &StGlobals) -> Result<Self, EmitError> {
        if st_reserved(&f.name) {
            return Err(unsupported(TARGET, format!("reserved ST name `{}`", f.name)));
        }
        let mut seen = BTreeSet::from([fn_var.to_ascii_uppercase()]);
        let mut frame = Self { names: BTreeMap::new(), inputs: Vec::new(), inouts: Vec::new(), locals: Vec::new() };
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
        let params = f.params.iter().map(|p| (p.name.as_str(), &p.ty));
        let sources: Vec<(&str, &MirType)> = params.chain(decls.iter().copied().filter(|(n, _)| !synthetic(n))).collect();
        let mut renamed = Vec::new();
        for &(raw, _) in &sources {
            match kept_name(raw, g)? {
                Some(name) => {
                    let kind = if f.params.iter().any(|p| p.name == raw) { "parameter" } else { "local" };
                    frame.names.insert(raw.to_string(), st_register_unique(&mut seen, &name, kind)?);
                }
                None => renamed.push(raw),
            }
        }
        for raw in renamed {
            frame.names.insert(raw.to_string(), fresh_name(&mut seen, raw, g));
        }
        for p in &f.params {
            let decl = (frame.names.get(&p.name).cloned().unwrap_or_default(), st_type(&p.ty, g)?);
            if p.mode == ParamMode::Edit || matches!(p.ty, MirType::Array(..)) { frame.inouts.push(decl) } else { frame.inputs.push(decl) }
        }
        for &(name, ty) in &sources[f.params.len()..] {
            frame.locals.push((frame.names.get(name).cloned().unwrap_or_default(), st_type(ty, g)?));
        }
        let mut olds = 0;
        for &(name, ty) in decls.iter().filter(|(n, _)| synthetic(n)) {
            let st = if results.contains(name) {
                "SAL_RES".to_string()
            } else if is_old(name) && top.contains(name) {
                olds += 1;
                format!("SAL_OLD_{}", olds - 1)
            } else {
                fresh_name(&mut seen, name, g)
            };
            if !frame.locals.iter().any(|(n, _)| *n == st) {
                frame.locals.push((st.clone(), st_type(ty, g)?));
            }
            frame.names.insert(name.to_string(), st);
        }
        Ok(frame)
    }
}
