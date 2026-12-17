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

#[path = "rust_proofs.rs"]
mod rust_proofs;

#[path = "rust_runtime.rs"]
mod rust_runtime;

#[path = "rust_stmt.rs"]
mod rust_stmt;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use rust_expr::{RsCx, rs_ty};
use rust_ops::{TARGET, rs_ident, rs_item_name, rs_local};
use rust_runtime::{RsUses, emit_rs_preamble};
use rust_stmt::rs_block;
pub use rust_proofs::{RustProvedEmit, emit_rust_with_proofs};
use sal_core::ast::{Module, ParamMode};
use sal_core::targets::TargetId;
use sal_mir::elide::ProvedNodes;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirLinkage, MirModule, MirStmt, MirType};
use super::EmitError;
use super::common::{check_module_ast_aliasing, unsupported};
use super::p112::attach_hash_helpers;
use super::p112_views::{attach_view_helpers, check_module_escaping_temp_views};
use super::mir_common::{MirNode, MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, mir_local_path, mir_uses_views, walk_block};

/// Records the locals `body` assigns or lends as `edit`.
// @sace-calls walk_block
fn scan_block(body: &[MirStmt], mutated: &mut BTreeSet<String>) {
    walk_block(body, &mut |node| match node {
        MirNode::Stmt(MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. }) => {
            mutated.insert(place.local.clone());
        }
        MirNode::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) => {
            for arg in args {
                if let MirArg::Place(p) = arg {
                    mutated.insert(p.local.clone());
                }
            }
        }
        _ => {}
    });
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

/// `pub fn` (a private `fn` for an internal function under `--proofs`): `edit` parameters are `&mut T`, `read` records `&T`, everything else by value. A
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
    let vis = if cx.proofs.is_some() && f.linkage == MirLinkage::Internal { "" } else { "pub " };
    let _ = writeln!(out, "{vis}fn {}{generics}({}){ret} {{", rs_item_name(&f.name), params.join(", "));
    rs_block(cx, out, &f.body, 4)?;
    out.push_str("}\n\n");
    Ok(())
}

/// Emit `module` for `rust` (`emit::emit_module` dispatches here).
// @sace-calls check_module_escaping_temp_views
// @sace-calls check_module_ast_aliasing
// @sace-calls lower_for_emit
// @sace-calls emit_lowered
pub fn emit_rust_from_module(module: &Module) -> Result<String, EmitError> {
    check_module_escaping_temp_views(module, TARGET)?;
    check_module_ast_aliasing(module, TARGET)?;
    emit_lowered(&lower_for_emit(module, TARGET)?, None)
}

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
/// Prints the lowered `mir`; `proofs` are the certified nodes of this very value (`--proofs`).
fn emit_lowered(mir: &MirModule, proofs: Option<&ProvedNodes>) -> Result<String, EmitError> {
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
    gate_mir(mir, TARGET, &MirTargetFeatures::from_target(TargetId::Rust))?;
    let hash = mir_hash_use(mir);
    let mut cx = RsCx { mir, uses: RsUses::default(), refs: BTreeMap::new(), mutated: BTreeSet::new(), slice_edited: BTreeSet::new(), mut_slices: BTreeSet::new(), temps: 0, proofs };
    let mut body = String::new();
    emit_types(mir, &mut body, &mut cx.uses)?;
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
    let out = attach_view_helpers(TARGET, out, mir_uses_views(mir));
    Ok(attach_hash_helpers(TARGET, out, hash))
}

/// The local a (possibly nested) `asSlice` / `subSlice` view borrows, and whether that local is
/// itself a `Slice`.
// @sace-calls mir_local_path
fn view_root(e: &MirExpr) -> Option<(String, bool)> {
    let MirExprKind::View { op: sal_mir::mir::ViewOp::AsSlice | sal_mir::mir::ViewOp::SubSlice, args } = &e.kind else { return None };
    let arg = args.first()?;
    view_root(arg).or_else(|| mir_local_path(arg).map(|(root, _)| (root.to_string(), matches!(arg.ty, MirType::Slice(_)))))
}

/// Roots of the `edit` slice views bound anywhere in `body` (nested `for` / `if` / `match`
/// blocks included): each must be declared `mut` to lend `&mut`.
// @sace-calls view_root
// @sace-calls walk_block
fn edit_view_lets(body: &[MirStmt], sl: &BTreeSet<String>, out: &mut Vec<(String, bool)>) {
    walk_block(body, &mut |node| {
        if let MirNode::Stmt(MirStmt::Let { name, value, .. }) = node
            && sl.contains(name)
        {
            out.extend(view_root(value));
        }
    });
}

/// Collects locals of type `Slice<T>` that are mutated in place (`sliceSet` or passed by `edit`).
// @sace-calls walk_block
fn scan_slice_edits(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    walk_block(stmts, &mut |node| match node {
        MirNode::Stmt(MirStmt::ArraySet { place, .. }) if matches!(place.ty, MirType::Slice(_)) => {
            out.insert(place.local.clone());
        }
        MirNode::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) => {
            for arg in args {
                if let MirArg::Place(p) = arg && matches!(p.ty, MirType::Slice(_)) {
                    out.insert(p.local.clone());
                }
            }
        }
        _ => {}
    });
}
