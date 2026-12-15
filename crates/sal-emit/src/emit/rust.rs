//! Rust 2024 emitter over `SAL-MIR`: [`lower_for_emit`] + [`gate_mir`], then declarations and
//! functions printed straight from the [`MirModule`] (MVS maps to `&T` / `&mut T` / `T`; only a
//! function returning a `Slice` view names one lifetime `'a`), `-D warnings` clean under
//! `#![forbid(unsafe_code)]`.

#[path = "rust_call.rs"]
mod rust_call;

#[path = "rust_expr.rs"]
mod rust_expr;

#[path = "rust_ops.rs"]
mod rust_ops;

#[path = "rust_runtime.rs"]
mod rust_runtime;

#[path = "rust_stmt.rs"]
mod rust_stmt;

use super::common::{check_call_aliasing, unsupported};
use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, mir_uses_views};
use super::p111_walk::Node;
use super::p112::{attach_hash_helpers, walk_fn};
use super::EmitError;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use rust_expr::{RsCx, rs_ty};
use rust_ops::{TARGET, rs_ident, rs_item_name, rs_local};
use rust_runtime::{RsUses, emit_rs_preamble};
use rust_stmt::rs_block;
use sal_core::ast::{Expr, Item, Module, ParamMode};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use super::p112_views::attach_view_helpers;

/// What Rust lowers: everything but `Bytes` builtins, `Own<T>` boxes, runtime containers, and
/// user externs (an `extern` block needs `unsafe`, which the emitted crate forbids). `Bytes`
/// values themselves are `Vec<u8>`.
const RUST_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_128bit: true, allow_64bit: true, allow_decimal: true, allow_string: true, allow_bytes: true,
    allow_choice_payload: true, allow_match: true, allow_recursion: true, allow_impure: true,
    allow_hash: true, allow_slice_scalar: true, allow_slice_agg: true, allow_own: false,
    allow_containers: false, allow_externs: false,
};

/// Source-level fail-closed checks `SAL-MIR` no longer sees: aliased `edit` arguments (Rust
/// would reject the overlapping borrows) and `asSlice` over a temporary (a dropped borrow).
// @sace-calls walk_fn
// @sace-calls check_call_aliasing
// @sace-calls require_view_place
// @sace-calls require_view_place
// @sace-calls check_escaping_temp_views
fn check_source(module: &Module) -> Result<(), EmitError> {
    let mut found = Ok(());
    for item in &module.items {
        let Item::Fn(f) = item else { continue };
        super::p112_views::check_escaping_temp_views(TARGET, &f.body)?;
        walk_fn(f, &mut |node| {
            if found.is_ok()
                && let Node::Expr(Expr::Call { args, .. }) = node
            {
                found = check_call_aliasing(args, TARGET);
            }
        });
    }
    found
}

/// Records the locals `body` assigns or lends as `edit`.
// @sace-calls scan_expr
fn scan_block(body: &[MirStmt], mutated: &mut BTreeSet<String>) {
    for stmt in body {
        let (exprs, blocks): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
            MirStmt::Let { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
            MirStmt::Assign { place, value } => {
                mutated.insert(place.local.clone());
                (vec![value], Vec::new())
            }
            MirStmt::ArraySet { place, index, value } => {
                mutated.insert(place.local.clone());
                (vec![index, value], Vec::new())
            }
            MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body.as_slice(), else_body.as_slice()]),
            MirStmt::While { cond, body } => (vec![cond], vec![body.as_slice()]),
            MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body.as_slice()]),
            MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
        };
        exprs.into_iter().for_each(|e| scan_expr(e, mutated));
        blocks.into_iter().for_each(|b| scan_block(b, mutated));
    }
}

fn scan_expr(e: &MirExpr, mutated: &mut BTreeSet<String>) {
    let kids: Vec<&MirExpr> = match &e.kind {
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) | MirExprKind::OwnNew(x) | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => vec![&**x],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args
            .iter()
            .filter_map(|arg| match arg {
                MirArg::Value(v) => Some(v),
                MirArg::Place(p) => {
                    mutated.insert(p.local.clone());
                    None
                }
            })
            .collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        _ => Vec::new(),
    };
    kids.into_iter().for_each(|k| scan_expr(k, mutated));
}

/// `unit` aliases, records, and choices (Rust resolves items in any order).
// @sace-calls rs_item_name
// @sace-calls rs_ident
// @sace-calls rs_ty
fn emit_types(mir: &MirModule, out: &mut String, uses: &mut RsUses) -> Result<(), EmitError> {
    for (name, ty) in &mir.units {
        let _ = writeln!(out, "pub type {} = {};", rs_item_name(name), rs_ty(ty, uses)?);
    }
    for r in mir.records.values() {
        let _ = writeln!(out, "#[derive(Debug, Clone, PartialEq)]\npub struct {} {{", rs_item_name(&r.name));
        for f in &r.fields {
            let _ = writeln!(out, "    pub {}: {},", rs_ident(&f.name), rs_ty(&f.ty, uses)?);
        }
        out.push_str("}\n\n");
    }
    for c in mir.choices.values() {
        let _ = writeln!(out, "#[derive(Debug, Clone, PartialEq)]\npub enum {} {{", rs_item_name(&c.name));
        for v in &c.variants {
            let fields = v.fields.iter().map(|f| Ok(format!("{}: {}", rs_ident(&f.name), rs_ty(&f.ty, uses)?)));
            let fields = fields.collect::<Result<Vec<String>, EmitError>>()?;
            if fields.is_empty() {
                let _ = writeln!(out, "    {},", rs_item_name(&v.name));
            } else {
                let _ = writeln!(out, "    {} {{ {} }},", rs_item_name(&v.name), fields.join(", "));
            }
        }
        out.push_str("}\n\n");
    }
    Ok(())
}

/// `&T` / `&mut T` / `&[T]` as `&'a ..` (`lt`: `"'a "` or empty).
fn with_lifetime(ty: &str, lt: &str) -> String {
    match ty.strip_prefix('&') {
        Some(rest) if !lt.is_empty() => format!("&{lt}{rest}"),
        _ => ty.to_string(),
    }
}

/// `pub fn`: `edit` parameters are `&mut T`, `read` records `&T`, everything else by value. A
/// function returning a `Slice` view ties it and every borrowed parameter to one `'a` (with no
/// borrowed parameter there is nothing the view could borrow, so it fails closed).
// @sace-calls rs_ty
// @sace-calls rs_local
// @sace-calls rs_item_name
// @sace-calls rs_block
// @sace-calls with_lifetime
// @sace-calls unsupported
fn emit_fn(cx: &mut RsCx<'_>, out: &mut String, f: &MirFunction, mutated: BTreeSet<String>) -> Result<(), EmitError> {
    cx.refs = BTreeMap::new();
    cx.mutated = mutated;
    cx.mut_slices = BTreeSet::new();
    cx.temps = 0;
    let borrows = |p: &sal_mir::mir::MirParam| p.mode == ParamMode::Edit || matches!(p.ty, MirType::Slice(_) | MirType::StrSlice) || (p.mode == ParamMode::Read && matches!(p.ty, MirType::Record(_)));
    let lt = if matches!(f.ret, MirType::Slice(_)) { "'a " } else { "" };
    if !lt.is_empty() && !f.params.iter().any(borrows) {
        return Err(unsupported(TARGET, format!("function `{}` returns a Slice view without borrowing any parameter", f.name)));
    }
    let mut params = Vec::with_capacity(f.params.len());
    for p in &f.params {
        let (t, name) = (rs_ty(&p.ty, &mut cx.uses)?, rs_local(&p.name));
        params.push(match p.mode {
            ParamMode::Edit => {
                if let MirType::Slice(elem) = &p.ty {
                    cx.mut_slices.insert(p.name.clone());
                    let et = rs_ty(elem, &mut cx.uses)?;
                    format!("{name}: &{lt}mut [{et}]")
                } else {
                    cx.refs.insert(p.name.clone(), true);
                    format!("{name}: &{lt}mut {t}")
                }
            }
            ParamMode::Read if matches!(p.ty, MirType::Record(_)) => {
                cx.refs.insert(p.name.clone(), false);
                format!("{name}: &{lt}{t}")
            }
            _ if cx.mutated.contains(&p.name) => format!("mut {name}: {}", with_lifetime(&t, lt)),
            _ => format!("{name}: {}", with_lifetime(&t, lt)),
        });
    }
    let ret = match f.ret {
        MirType::Unit => String::new(),
        _ => format!(" -> {}", with_lifetime(&rs_ty(&f.ret, &mut cx.uses)?, lt)),
    };
    let generics = if lt.is_empty() { "" } else { "<'a>" };
    let _ = writeln!(out, "pub fn {}{generics}({}){ret} {{", rs_item_name(&f.name), params.join(", "));
    rs_block(cx, out, &f.body, 4)?;
    out.push_str("}\n\n");
    Ok(())
}

/// Emit `module` for `rust` (`emit::emit_module` dispatches here). A failure on a module that
/// uses `Own<T>`, typed containers, or `StrSlice` reports that heap-runtime root cause.
// @sace-calls check_source
// @sace-calls emit_mir
// @sace-calls gate
pub fn emit_rust_from_module(module: &Module) -> Result<String, EmitError> {
    check_source(module)?;
    emit_mir(module).map_err(|e| {
        let items: Vec<&Item> = module.items.iter().collect();
        match super::p112::gate(&items, TARGET) {
            Err(heap) => heap,
            Ok(()) => e,
        }
    })
}

// @sace-calls lower_for_emit
// @sace-calls gate_mir
// @sace-calls scan_block
// @sace-calls scan_slice_edits
// @sace-calls mir_hash_use
// @sace-calls mir_uses_views
// @sace-calls emit_types
// @sace-calls emit_fn
// @sace-calls emit_rs_preamble
// @sace-calls attach_view_helpers
// @sace-calls attach_hash_helpers
// @sace-calls edit_view_lets
fn emit_mir(module: &Module) -> Result<String, EmitError> {
    let mir = lower_for_emit(module, TARGET)?;
    let scanned: Vec<(BTreeSet<String>, BTreeSet<String>)> = mir.functions.iter().map(|f| {
        let (mut set, mut sl) = (BTreeSet::new(), BTreeSet::new());
        scan_block(&f.body, &mut set);
        scan_slice_edits(&f.body, &mut sl);
        for _ in 0..4 {
            let mut extra = Vec::new();
            edit_view_lets(&f.body, &sl, &mut extra);
            let before = (set.len(), sl.len());
            for (root, is_slice) in extra {
                set.insert(root.clone());
                if is_slice { sl.insert(root); }
            }
            if (set.len(), sl.len()) == before { break; }
        }
        (set, sl)
    }).collect();
    gate_mir(&mir, TARGET, &RUST_FEATURES)?;
    let hash = mir_hash_use(&mir);
    let mut cx = RsCx { mir: &mir, uses: RsUses::default(), refs: BTreeMap::new(), mutated: BTreeSet::new(), slice_edited: BTreeSet::new(), mut_slices: BTreeSet::new(), temps: 0 };
    let mut body = String::new();
    emit_types(&mir, &mut body, &mut cx.uses)?;
    // Name order, like the records and choices: the output never depends on source order.
    let mut fns: Vec<_> = mir.functions.iter().zip(scanned).collect();
    fns.sort_by(|a, b| a.0.name.cmp(&b.0.name));
    for (f, (set, sl)) in fns {
        cx.slice_edited = sl;
        emit_fn(&mut cx, &mut body, f, set)?;
    }
    cx.uses.uses_decimal |= hash.dec;
    let mut out = String::with_capacity(body.len() + 512);
    emit_rs_preamble(&mut out, &cx.uses);
    out.push_str(&body);
    let out = attach_view_helpers(TARGET, out, mir_uses_views(&mir));
    Ok(attach_hash_helpers(TARGET, out, hash))
}

/// The local a (possibly nested) `asSlice` / `subSlice` view borrows, and whether that local is
/// itself a `Slice`.
// @sace-calls local_path
fn view_root(e: &MirExpr) -> Option<(String, bool)> {
    let MirExprKind::View { op: sal_mir::mir::ViewOp::AsSlice | sal_mir::mir::ViewOp::SubSlice, args } = &e.kind else { return None };
    let arg = args.first()?;
    view_root(arg).or_else(|| rust_expr::local_path(arg).map(|(root, _)| (root.to_string(), matches!(arg.ty, MirType::Slice(_)))))
}

/// Roots of the `edit` slice views bound anywhere in `body` (nested `for` / `if` / `match`
/// blocks included): each must be declared `mut` to lend `&mut`.
// @sace-calls view_root
fn edit_view_lets(body: &[MirStmt], sl: &BTreeSet<String>, out: &mut Vec<(String, bool)>) {
    for s in body {
        match s {
            MirStmt::Let { name, value, .. } if sl.contains(name) => out.extend(view_root(value)),
            MirStmt::If { then_body, else_body, .. } => {
                edit_view_lets(then_body, sl, out);
                edit_view_lets(else_body, sl, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => edit_view_lets(body, sl, out),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| edit_view_lets(&a.body, sl, out)),
            _ => {}
        }
    }
}

/// Collects locals of type `Slice<T>` that are mutated in place (`sliceSet` or passed by `edit`).
fn scan_slice_edits(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    fn walk_e(e: &MirExpr, out: &mut BTreeSet<String>) {
        if let MirExprKind::Call { args, .. } = &e.kind {
            for arg in args {
                match arg {
                    MirArg::Place(p) if matches!(p.ty, MirType::Slice(_)) => { out.insert(p.local.clone()); }
                    MirArg::Value(v) => walk_e(v, out),
                    MirArg::Place(_) => {}
                }
            }
            return;
        }
        let kids: Vec<&MirExpr> = match &e.kind {
            MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) => vec![&**x],
            MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
            MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
            _ => Vec::new(),
        };
        kids.into_iter().for_each(|k| walk_e(k, out));
    }
    for s in stmts {
        match s {
            MirStmt::ArraySet { place, index, value } => {
                if matches!(place.ty, MirType::Slice(_)) { out.insert(place.local.clone()); }
                walk_e(index, out); walk_e(value, out);
            }
            MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => walk_e(e, out),
            MirStmt::If { cond, then_body, else_body } => { walk_e(cond, out); scan_slice_edits(then_body, out); scan_slice_edits(else_body, out); }
            MirStmt::While { cond, body } => { walk_e(cond, out); scan_slice_edits(body, out); }
            MirStmt::ForRange { start, end, body, .. } => { walk_e(start, out); walk_e(end, out); scan_slice_edits(body, out); }
            MirStmt::Match { scrutinee, arms } => { walk_e(scrutinee, out); arms.iter().for_each(|a| scan_slice_edits(&a.body, out)); }
            MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => {}
        }
    }
}
