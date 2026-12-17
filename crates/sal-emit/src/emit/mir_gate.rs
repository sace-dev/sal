//! Target capability gate over `SAL-MIR`, derived directly from [`sal_core::targets::TargetProfile`].
//!
//! Every source emitter gates its lowered [`MirModule`] through [`gate_mir`] using
//! [`MirTargetFeatures::from_target`], so the checker (`sal-core`), `sal-mir` target specs, and
//! all seven source emitters execute off the exact same capability matrix.

#![forbid(unsafe_code)]

use super::EmitError;
use super::common::unsupported;
use super::mir_common::{MirNode, fn_callees, is_hash_fn, mir_place_path, walk_block};
use sal_core::ast::ParamMode;
use sal_core::builtins::BUILTIN_SPECS;
use sal_core::targets::{BuiltinSupport, EditSupport, TargetId, profile_of};
use sal_mir::mir::{MirArg, MirExprKind, MirModule, MirParam, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Shared diagnostic for constructs requiring the SAL heap runtime.
pub(crate) const HEAP_WHY: &str =
    "Own boxes, typed containers and StrSlice views need the SAL heap runtime, which source emitters do not link yet";

/// Which `SAL-MIR` constructs a source target lowers; every field comes directly from
/// [`sal_core::targets::TargetProfile`] via [`Self::from_target`].
#[allow(clippy::struct_excessive_bools)] // Independent capability flags mirrored from TargetProfile.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MirTargetFeatures {
    pub allow_128bit: bool,
    pub allow_64bit: bool,
    pub allow_decimal: bool,
    pub allow_string: bool,
    pub allow_bytes: bool,
    pub allow_choice_payload: bool,
    pub allow_match: bool,
    pub allow_recursion: bool,
    pub allow_impure: bool,
    pub allow_hash: bool,
    pub allow_slice_scalar: bool,
    pub allow_slice_agg: bool,
    /// Borrowed UTF-8 `StrSlice` views (native/heap runtime or C `--header` FFI prototypes).
    pub allow_str_slice: bool,
    pub allow_own: bool,
    pub allow_containers: bool,
    pub allow_externs: bool,
    /// `gpuSample*` texture reads (GPU shader targets).
    pub allow_gpu_texture: bool,
    pub edit: EditSupport,
    pub builtins: BuiltinSupport,
}

impl MirTargetFeatures {
    /// Derives the MIR gate flags of `id` directly from `sal_core::targets::profile_of(id)`.
    #[must_use]
    pub(crate) const fn from_target(id: TargetId) -> Self {
        let p = profile_of(id);
        Self {
            allow_128bit: p.int128,
            allow_64bit: p.scalar64,
            allow_decimal: p.decimal,
            allow_string: p.string,
            allow_bytes: p.bytes,
            allow_choice_payload: p.payload_choice,
            allow_match: p.match_,
            allow_recursion: p.recursion,
            allow_impure: p.effects,
            allow_hash: p.hash,
            allow_slice_scalar: p.slice,
            allow_slice_agg: p.slice_agg,
            allow_str_slice: p.heap,
            allow_own: p.heap,
            allow_containers: p.heap,
            allow_externs: p.ffi,
            allow_gpu_texture: p.gpu_texture,
            edit: p.edit,
            builtins: p.builtins,
        }
    }
}

/// Source-like spelling of `ty` for diagnostics (`Pool<Int64>`, `Own<Int32>`, `Slice<Int64>`).
fn show_mir_type(ty: &MirType) -> String {
    match ty {
        MirType::Int(w) => format!("{w:?}"),
        MirType::Record(n) | MirType::Choice(n) => n.clone(),
        MirType::Own(e) => format!("Own<{}>", show_mir_type(e)),
        MirType::Slice(e) => format!("Slice<{}>", show_mir_type(e)),
        MirType::Array(e, n) => format!("Array<{}, {n}>", show_mir_type(e)),
        MirType::Container(fam, args) => {
            format!("{fam}<{}>", args.iter().map(show_mir_type).collect::<Vec<_>>().join(", "))
        }
        MirType::Handle => "opaque runtime handle".to_string(),
        other => format!("{other:?}"),
    }
}

fn is_scalar(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool | MirType::Decimal
    )
}

/// Why `ty` (or a type nested in it) is outside `feats`, if it is.
// @sace-calls is_scalar
// @sace-calls show_mir_type
fn type_denial(ty: &MirType, feats: &MirTargetFeatures) -> Option<String> {
    let wide = matches!(ty, MirType::Int(w) if w.bit_width() == 64) || *ty == MirType::Float64;
    match ty {
        MirType::Own(_) if !feats.allow_own => Some(format!("`{}`: {HEAP_WHY}", show_mir_type(ty))),
        MirType::Handle | MirType::Container(..) if !feats.allow_containers => {
            Some(format!("`{}`: {HEAP_WHY}", show_mir_type(ty)))
        }
        MirType::StrSlice if !feats.allow_str_slice => Some(format!("`StrSlice`: {HEAP_WHY}")),
        MirType::Int(w) if w.bit_width() == 128 && !feats.allow_128bit => {
            Some(format!("128-bit integers (`{}`)", show_mir_type(ty)))
        }
        _ if wide && !feats.allow_64bit => Some(format!("64-bit scalars (`{}`)", show_mir_type(ty))),
        MirType::Decimal if !feats.allow_decimal => Some("Decimal".to_string()),
        MirType::String if !feats.allow_string => Some("String".to_string()),
        MirType::Bytes if !feats.allow_bytes => Some("Bytes".to_string()),
        MirType::Slice(e) if is_scalar(e) && !feats.allow_slice_scalar => {
            Some(format!("`{}`: borrowed Slice views", show_mir_type(ty)))
        }
        MirType::Slice(e) if !is_scalar(e) && !feats.allow_slice_agg => {
            Some(format!("`{}`: aggregate Slice views", show_mir_type(ty)))
        }
        MirType::Array(e, _) | MirType::Own(e) | MirType::Slice(e) => type_denial(e, feats),
        MirType::Container(_, args) => args.iter().find_map(|a| type_denial(a, feats)),
        _ => None,
    }
}

/// Why calling the runtime symbol `symbol` is outside `feats`, if it is.
// @sace-calls is_hash_fn
fn runtime_denial(symbol: &str, feats: &MirTargetFeatures) -> Option<String> {
    if is_hash_fn(symbol) {
        return (!feats.allow_hash).then(|| "structural `hash`".to_string());
    }
    if feats.builtins.all {
        return None;
    }
    if symbol.starts_with("sal_rt_dec_") {
        return (!(feats.allow_decimal && feats.builtins.decimal)).then(|| "Decimal".to_string());
    }
    if matches!(symbol, "sal_rt_str_len" | "sal_rt_str_eq" | "sal_rt_str_byte_at") {
        return (!(feats.allow_string && feats.builtins.string_view)).then(|| "String".to_string());
    }
    if symbol == "sal_rt_str_concat" {
        if !feats.allow_string {
            return Some("String".to_string());
        }
        return (!feats.builtins.string_concat).then(|| format!("`stringConcat`: {HEAP_WHY}"));
    }
    let sal_name = BUILTIN_SPECS
        .iter()
        .find(|s| s.rt_symbol == symbol)
        .map_or(symbol, |s| s.name);
    Some(format!("`{sal_name}`: {HEAP_WHY}"))
}

// @sace-calls type_denial
fn gate_ty(ty: &MirType, at: &str, target: &'static str, feats: &MirTargetFeatures) -> Result<(), EmitError> {
    type_denial(ty, feats).map_or(Ok(()), |why| {
        let msg = if why == "Decimal" { why } else { format!("{why} in {at}") };
        Err(unsupported(target, msg))
    })
}

/// Field-path MVS aliasing between the arguments of one `SAL-MIR` call: two places conflict iff
/// one segment path is a prefix of the other and at least one is `edit` / `take` (`take` moves
/// the whole root variable).
// @sace-calls mir_place_path
// @sace-calls unsupported
pub(crate) fn check_mir_aliasing(
    args: &[MirArg],
    modes: &[ParamMode],
    target: &'static str,
) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, bool)> = Vec::with_capacity(args.len());
    for (idx, arg) in args.iter().enumerate() {
        let (mut path, mode) = match arg {
            MirArg::Place(p) => (
                std::iter::once(p.local.as_str())
                    .chain(p.fields.iter().map(String::as_str))
                    .collect(),
                ParamMode::Edit,
            ),
            MirArg::Value(v) => match mir_place_path(v) {
                Some(path) => (path, modes.get(idx).copied().unwrap_or(ParamMode::Read)),
                None => continue,
            },
        };
        if mode == ParamMode::Take {
            path.truncate(1);
        }
        let excl = mode != ParamMode::Read;
        let clash = seen
            .iter()
            .any(|(prev, prev_excl)| (excl || *prev_excl) && prev.iter().zip(&path).all(|(a, b)| a == b));
        if clash {
            return Err(unsupported(target, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, excl));
    }
    Ok(())
}

/// Why the statement or expression `node` is outside `feats`, if it is.
// @sace-calls is_hash_fn
// @sace-calls type_denial
// @sace-calls runtime_denial
// @sace-calls check_mir_aliasing
fn node_denial(mir: &MirModule, node: MirNode<'_>, target: &'static str, feats: &MirTargetFeatures) -> Option<String> {
    let deny = |ok: bool, why: &str| (!ok).then(|| why.to_string());
    match node {
        MirNode::Stmt(MirStmt::Let { ty, value, .. }) => {
            if let MirExprKind::Runtime { symbol, .. } = &value.kind
                && let Some(why) = runtime_denial(symbol, feats)
            {
                return Some(why);
            }
            type_denial(ty, feats)
        }
        MirNode::Stmt(MirStmt::ForRange { ty, .. }) => type_denial(ty, feats),
        MirNode::Stmt(MirStmt::Match { .. }) => deny(feats.allow_match, "match"),
        MirNode::Stmt(MirStmt::Drop(p)) => {
            deny(feats.allow_own || !mir.needs_drop(&p.ty), &format!("`Own<T>` drop: {HEAP_WHY}"))
        }
        MirNode::Stmt(_) => None,
        MirNode::Expr(e) => {
            if let MirExprKind::Runtime { symbol, .. } = &e.kind
                && let Some(why) = runtime_denial(symbol, feats)
            {
                return Some(why);
            }
            type_denial(&e.ty, feats).or_else(|| match &e.kind {
                MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => {
                    deny(feats.allow_own, &format!("`own` / `unbox`: {HEAP_WHY}"))
                }
                MirExprKind::DecLit(_) => deny(feats.allow_decimal, "Decimal"),
                MirExprKind::FloatMath { op, .. } if op.is_gpu_sample() => deny(feats.allow_gpu_texture, "`gpuSample*` texture reads (GPU targets only)"),
                MirExprKind::Str(_) => deny(feats.allow_string, "String"),
                MirExprKind::Call { callee, args } => {
                    if is_hash_fn(callee) {
                        return deny(feats.allow_hash, "structural `hash`");
                    }
                    let modes: Vec<ParamMode> = mir
                        .function(callee)
                        .map(|f| &f.params)
                        .or_else(|| mir.extern_fn(callee).map(|e| &e.params))
                        .map_or_else(Vec::new, |ps| ps.iter().map(|p| p.mode).collect());
                    check_mir_aliasing(args, &modes, target)
                        .err()
                        .map(|EmitError::Unsupported { construct, .. }| construct)
                }
                _ => None,
            })
        }
    }
}

fn check_edit_param(p: &MirParam, target: &'static str, edit: EditSupport) -> Result<(), EmitError> {
    if p.mode != ParamMode::Edit {
        return Ok(());
    }
    let ok = match &p.ty {
        MirType::Record(_) | MirType::Array(..) => true,
        MirType::Choice(_) => edit.choice,
        MirType::Slice(_) => edit.slice,
        _ => edit.scalar,
    };
    if ok {
        Ok(())
    } else {
        Err(unsupported(target, format!("scalar `edit` parameter `{}`", p.name)))
    }
}

fn on_cycle<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>, node: &'a str, state: &mut BTreeMap<&'a str, bool>) -> Option<&'a str> {
    state.insert(node, true);
    for &callee in graph.get(node).into_iter().flatten() {
        match state.get(callee) {
            Some(true) => return Some(callee),
            Some(false) => {}
            None if graph.contains_key(callee) => {
                if let Some(hit) = on_cycle(graph, callee, state) { return Some(hit); }
            }
            None => {}
        }
    }
    state.insert(node, false);
    None
}

// @sace-calls fn_callees
// @sace-calls on_cycle
fn recursive_fn(mir: &MirModule) -> Option<&str> {
    let graph: BTreeMap<&str, BTreeSet<&str>> = mir.functions.iter().map(|f| (f.name.as_str(), fn_callees(f))).collect();
    let mut state = BTreeMap::new();
    graph.keys().find_map(|&n| (!state.contains_key(n)).then(|| on_cycle(&graph, n, &mut state)).flatten())
}

/// Fail closed on the first construct of `mir` outside `feats`: `unit` bases, aggregate fields,
/// payload choices, externs, signatures (including `edit` pass-by-reference support), locals,
/// statements, expressions, runtime builtins, call aliasing, purity, and recursion.
// @sace-calls gate_heap
// @sace-calls gate_ty
// @sace-calls check_edit_param
// @sace-calls node_denial
// @sace-calls is_hash_fn
// @sace-calls recursive_fn
// @sace-calls walk_block
pub(crate) fn gate_mir(mir: &MirModule, target: &'static str, feats: &MirTargetFeatures) -> Result<(), EmitError> {
    gate_heap(mir, target, feats)?;
    for (name, ty) in &mir.units {
        gate_ty(ty, &format!("unit `{name}`"), target, feats)?;
    }
    for c in mir.choices.values() {
        if !feats.allow_choice_payload && c.variants.iter().any(|v| !v.fields.is_empty()) {
            let kind = if c.name.starts_with("__sal_opt_") {
                "Option payload choice"
            } else if c.name.starts_with("__sal_res_") {
                "Result payload choice"
            } else {
                "payload choice"
            };
            return Err(unsupported(target, format!("{kind} `{}`", c.name)));
        }
        let mut fields = c.variants.iter().flat_map(|v| &v.fields);
        fields.try_for_each(|f| gate_ty(&f.ty, &format!("choice `{}`", c.name), target, feats))?;
        if !feats.allow_match && !feats.allow_choice_payload {
            return Err(unsupported(target, format!("choice `{}`", c.name)));
        }
    }
    for r in mir.records.values() {
        r.fields.iter().try_for_each(|f| gate_ty(&f.ty, &format!("record `{}`", r.name), target, feats))?;
    }
    for e in &mir.externs {
        let at = format!("extern function `{}`", e.name);
        match (is_hash_fn(&e.name), feats.allow_hash, feats.allow_externs) {
            (true, false, _) => return Err(unsupported(target, format!("structural `hash` ({at})"))),
            (false, _, false) => return Err(unsupported(target, at)),
            (true, true, _) => {}
            (false, _, true) => {
                e.params.iter().map(|p| &p.ty).chain([&e.ret]).try_for_each(|t| gate_ty(t, &at, target, feats))?;
            }
        }
    }
    for f in &mir.functions {
        let at = format!("function `{}`", f.name);
        if !feats.allow_impure && !f.pure {
            return Err(unsupported(target, format!("effectful {at}")));
        }
        for p in &f.params {
            gate_ty(&p.ty, &at, target, feats)?;
            check_edit_param(p, target, feats.edit)?;
        }
        gate_ty(&f.ret, &at, target, feats)?;
        let mut found: Option<String> = None;
        walk_block(&f.body, &mut |node| {
            if found.is_none() {
                found = node_denial(mir, node, target, feats);
            }
        });
        if let Some(why) = found {
            return Err(unsupported(target, format!("{why} in {at}")));
        }
    }
    match recursive_fn(mir) {
        Some(name) if !feats.allow_recursion => Err(unsupported(target, format!("recursive call: recursive function `{name}`"))),
        _ => Ok(()),
    }
}

/// Module-wide heap-runtime priority pass: when `feats` omits the SAL heap runtime, any
/// `Own<T>`, typed container, `StrSlice` (unless `allow_str_slice`), or heap runtime builtin
/// fails closed with `HEAP_WHY` before secondary width/choice diagnostics mask it.
// @sace-calls type_denial
// @sace-calls runtime_denial
// @sace-calls walk_block
fn gate_heap(mir: &MirModule, target: &'static str, feats: &MirTargetFeatures) -> Result<(), EmitError> {
    if feats.allow_own && feats.allow_containers && feats.allow_str_slice && feats.builtins.all {
        return Ok(());
    }
    let check_ty = |ty: &MirType, at: &str| -> Result<(), EmitError> {
        match type_denial(ty, feats) {
            Some(why) if why.contains("heap runtime") => Err(unsupported(target, format!("{why} in {at}"))),
            _ => Ok(()),
        }
    };
    for (name, ty) in &mir.units {
        check_ty(ty, &format!("unit `{name}`"))?;
    }
    for r in mir.records.values() {
        r.fields.iter().try_for_each(|f| check_ty(&f.ty, &format!("record `{}`", r.name)))?;
    }
    for c in mir.choices.values() {
        c.variants.iter().flat_map(|v| &v.fields).try_for_each(|f| check_ty(&f.ty, &format!("choice `{}`", c.name)))?;
    }
    for e in &mir.externs {
        if !is_hash_fn(&e.name) && feats.allow_externs {
            let at = format!("extern function `{}`", e.name);
            e.params.iter().map(|p| &p.ty).chain([&e.ret]).try_for_each(|t| check_ty(t, &at))?;
        }
    }
    for f in &mir.functions {
        let at = format!("function `{}`", f.name);
        f.params.iter().map(|p| &p.ty).chain([&f.ret]).try_for_each(|t| check_ty(t, &at))?;
        let mut found: Option<String> = None;
        walk_block(&f.body, &mut |node| {
            if found.is_some() { return; }
            found = match node {
                MirNode::Stmt(MirStmt::Let { ty, value, .. }) => {
                    if let MirExprKind::Runtime { symbol, .. } = &value.kind
                        && let Some(w) = runtime_denial(symbol, feats)
                        && w.contains("heap runtime")
                    {
                        Some(w)
                    } else {
                        type_denial(ty, feats).filter(|w| w.contains("heap runtime"))
                    }
                }
                MirNode::Stmt(MirStmt::Drop(p)) if !feats.allow_own && mir.needs_drop(&p.ty) => {
                    Some(format!("`Own<T>` drop: {HEAP_WHY}"))
                }
                MirNode::Expr(e) => {
                    if let MirExprKind::Runtime { symbol, .. } = &e.kind
                        && let Some(w) = runtime_denial(symbol, feats)
                        && w.contains("heap runtime")
                    {
                        Some(w)
                    } else if matches!(&e.kind, MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_))
                        && !feats.allow_own
                    {
                        Some(format!("`own` / `unbox`: {HEAP_WHY}"))
                    } else {
                        type_denial(&e.ty, feats).filter(|w| w.contains("heap runtime"))
                    }
                }
                _ => None,
            };
        });
        if let Some(why) = found {
            return Err(unsupported(target, format!("{why} in {at}")));
        }
    }
    Ok(())
}
