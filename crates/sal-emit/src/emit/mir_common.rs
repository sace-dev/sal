//! Shared `SAL-MIR` scaffolding for the seven source emitters: each migrates by replacing its
//! `emit_<target>_from_module` body with [`lower_for_emit`] (fail-closed on `interface` and
//! `Secret<T>`, [`sal_mir::mir::MirError`] -> [`EmitError::Unsupported`]) + [`gate_mir`] (per-target
//! [`MirTargetFeatures`] over every declaration, signature, local, statement, expression, and the
//! call graph) + its own printer, reusing [`topo_type_order`], [`mir_hash_use`],
//! [`mir_uses_decimal`], [`mir_uses_views`], and [`mir_ident_mangle`].

#![forbid(unsafe_code)]

use super::EmitError;
use super::common::unsupported;
use super::p111_walk::node_types;
use super::p112::{DEC_HASH, HashUse, walk_fn};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use sal_core::ast::{Item, Module, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// `sal_rt_hash_init` / `sal_rt_hash_mix`: the structural-hash mixing externs.
const MIX_FNS: [&str; 2] = ["sal_rt_hash_init", "sal_rt_hash_mix"];

/// One node visited by [`walk_block`] / [`walk_expr`] (pre-order, source order).
#[derive(Clone, Copy)]
pub(super) enum MirNode<'a> { Stmt(&'a MirStmt), Expr(&'a MirExpr) }

// @sace-calls walk_stmt
fn walk_block<'a>(body: &'a [MirStmt], visit: &mut dyn FnMut(MirNode<'a>)) {
    for stmt in body { walk_stmt(stmt, visit); }
}

// @sace-calls walk_expr
// @sace-calls walk_block
fn walk_stmt<'a>(stmt: &'a MirStmt, visit: &mut dyn FnMut(MirNode<'a>)) {
    visit(MirNode::Stmt(stmt));
    let (exprs, blocks): (Vec<&MirExpr>, Vec<&[MirStmt]>) = match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => (vec![e], Vec::new()),
        MirStmt::If { cond, then_body, else_body } => (vec![cond], vec![then_body.as_slice(), else_body.as_slice()]),
        MirStmt::While { cond, body } => (vec![cond], vec![body.as_slice()]),
        MirStmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body.as_slice()]),
        MirStmt::ArraySet { index, value, .. } => (vec![index, value], Vec::new()),
        MirStmt::Match { scrutinee, arms } => (vec![scrutinee], arms.iter().map(|arm| arm.body.as_slice()).collect()),
        MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => (Vec::new(), Vec::new()),
    };
    for e in exprs { walk_expr(e, visit); }
    for b in blocks { walk_block(b, visit); }
}

fn walk_expr<'a>(expr: &'a MirExpr, visit: &mut dyn FnMut(MirNode<'a>)) {
    visit(MirNode::Expr(expr));
    let kids: Vec<&MirExpr> = match &expr.kind {
        MirExprKind::Field { base: e, .. } | MirExprKind::Unary { operand: e, .. } | MirExprKind::Cast(e) | MirExprKind::BitCount(_, e) | MirExprKind::OwnNew(e) | MirExprKind::Unbox { boxed: e, .. } | MirExprKind::DeepClone(e) => vec![&**e],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&**a, &**b],
        MirExprKind::Call { args, .. } => args.iter().filter_map(|arg| match arg { MirArg::Value(v) => Some(v), MirArg::Place(_) => None }).collect(),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => Vec::new(),
    };
    for e in kids { walk_expr(e, visit); }
}

/// Visits every statement and expression of every function body in `mir`.
// @sace-calls walk_block
pub(super) fn walk_module<'a>(mir: &'a MirModule, visit: &mut dyn FnMut(MirNode<'a>)) {
    mir.functions.iter().for_each(|f| walk_block(&f.body, visit));
}

fn mentions_secret(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_) => false,
        TypeExpr::Generic { name, args } => name == "Secret" || args.iter().any(mentions_secret),
        TypeExpr::Array { elem, .. } => mentions_secret(elem),
        TypeExpr::Fn { params, ret, .. } => params.iter().any(|p| mentions_secret(&p.ty)) || mentions_secret(ret),
    }
}

/// The first `Secret<T>` written in a declaration, signature, `let`, cast, call type argument,
/// `secret(...)` call, or closure signature (closure bodies included) of `module`.
// @sace-calls walk_fn
// @sace-calls mentions_secret
// @sace-calls node_types
fn find_secret(module: &Module) -> Option<String> {
    let user_secret = module.items.iter().any(|item| matches!(item, Item::Fn(f) if f.sig.name == "secret"));
    let secret_call = TypeExpr::Generic { name: "Secret".to_string(), args: vec![TypeExpr::named("_")] };
    let mut found: Option<String> = None;
    let mut note = |ty: &TypeExpr| {
        if found.is_none() && mentions_secret(ty) {
            found = Some(ty.to_string());
        }
    };
    for item in &module.items {
        match item {
            Item::Unit(u) => note(&u.base),
            Item::Record(r) => r.fields.iter().for_each(|f| note(&f.ty)),
            Item::Choice(c) => c.variants.iter().flat_map(|v| &v.fields).for_each(|f| note(&f.ty)),
            Item::ExternFn(sig) => sig.params.iter().map(|p| &p.ty).chain([&sig.ret]).for_each(&mut note),
            Item::Fn(f) => {
                f.sig.params.iter().map(|p| &p.ty).chain([&f.sig.ret]).for_each(&mut note);
                walk_fn(f, &mut |node| {
                    node_types(node).into_iter().for_each(&mut note);
                    if !user_secret
                        && matches!(node, super::p111_walk::Node::Expr(sal_core::ast::Expr::Call { callee, .. }) if callee == "secret")
                    {
                        note(&secret_call);
                    }
                });
            }
            Item::Interface(_) | Item::Test(_) | Item::Law(_) => {}
        }
    }
    found
}

/// Fail-closed `SAL-MIR` front door for `target`: rejects `interface` items and `Secret<T>` (host
/// code cannot enforce information flow; only C11 scrubs, at each `Drop`), then lowers it all.
// @sace-calls find_secret
// @sace-calls lower_module_to_mir
// @sace-calls unsupported
pub(crate) fn lower_for_emit(module: &Module, target: &'static str) -> Result<MirModule, EmitError> {
    if let Some(Item::Interface(i)) = module.items.iter().find(|i| matches!(i, Item::Interface(_))) {
        return Err(unsupported(target, format!("interface `{}`", i.name)));
    }
    if let Some(ty) = find_secret(module).filter(|_| target != "c") {
        return Err(unsupported(target, format!("`{ty}`: Secret values")));
    }
    sal_mir::mir::lower_module_to_mir(module, None).map_err(|e| unsupported(target, e.to_string()))
}

/// Which `SAL-MIR` constructs a source target lowers; a `false` flag fails closed in
/// [`gate_mir`]. `allow_64bit` covers `Int64` / `UInt64` / `Float64`; `allow_slice_scalar`
/// covers `Slice<T>` over scalars (and `StrSlice` with `allow_string`); `allow_slice_agg`
/// covers `Slice<T>` over aggregates; `allow_containers` covers typed runtime containers,
/// opaque handles, and non-decimal runtime builtins; `allow_externs` covers user externs
/// (structural-hash externs fall under `allow_hash`); `allow_impure` admits functions without
/// `effects none`.
#[allow(clippy::struct_excessive_bools)] // Independent capability flags, not a state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct MirTargetFeatures {
    pub allow_128bit: bool, pub allow_64bit: bool, pub allow_decimal: bool, pub allow_string: bool, pub allow_bytes: bool,
    pub allow_choice_payload: bool, pub allow_match: bool, pub allow_recursion: bool, pub allow_impure: bool,
    pub allow_hash: bool, pub allow_slice_scalar: bool, pub allow_slice_agg: bool, pub allow_own: bool,
    pub allow_containers: bool, pub allow_externs: bool,
}

fn is_hash_fn(name: &str) -> bool { MIX_FNS.contains(&name) || name == DEC_HASH }
fn is_scalar(ty: &MirType) -> bool { matches!(ty, MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool) }

/// Why `ty` (or a type nested in it) is outside `feats`, if it is.
// @sace-calls is_scalar
fn type_denial(ty: &MirType, feats: &MirTargetFeatures) -> Option<&'static str> {
    let wide = matches!(ty, MirType::Int(w) if w.bit_width() == 64) || *ty == MirType::Float64;
    match ty {
        MirType::Int(w) if w.bit_width() == 128 && !feats.allow_128bit => Some("128-bit integers"),
        _ if wide && !feats.allow_64bit => Some("64-bit scalars"),
        MirType::Decimal if !feats.allow_decimal => Some("Decimal"),
        MirType::String if !feats.allow_string => Some("String"),
        MirType::Bytes if !feats.allow_bytes => Some("Bytes"),
        MirType::Handle | MirType::Container(..) if !feats.allow_containers => Some("runtime containers"),
        MirType::Own(_) if !feats.allow_own => Some("Own<T> boxes"),
        MirType::StrSlice if !(feats.allow_string && feats.allow_slice_scalar) => Some("StrSlice views"),
        MirType::Slice(e) if is_scalar(e) && !feats.allow_slice_scalar => Some("scalar Slice views"),
        MirType::Slice(e) if !is_scalar(e) && !feats.allow_slice_agg => Some("aggregate Slice views"),
        MirType::Array(e, _) | MirType::Own(e) | MirType::Slice(e) => type_denial(e, feats),
        MirType::Container(_, args) => args.iter().find_map(|a| type_denial(a, feats)),
        _ => None,
    }
}

// @sace-calls type_denial
fn gate_ty(ty: &MirType, at: &str, target: &'static str, feats: &MirTargetFeatures) -> Result<(), EmitError> {
    type_denial(ty, feats).map_or(Ok(()), |why| Err(unsupported(target, format!("{why} (`{ty:?}`) in {at}"))))
}

/// Why the statement or expression `node` is outside `feats` (its own type included), if it is.
// @sace-calls is_hash_fn
// @sace-calls type_denial
fn node_denial(mir: &MirModule, node: MirNode<'_>, feats: &MirTargetFeatures) -> Option<String> {
    let deny = |ok: bool, why: &str| (!ok).then(|| why.to_string());
    match node {
        MirNode::Stmt(MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. }) => type_denial(ty, feats).map(|w| format!("{w} (`{ty:?}`)")),
        MirNode::Stmt(MirStmt::Match { .. }) => deny(feats.allow_match, "match"),
        MirNode::Stmt(MirStmt::Drop(p)) => deny(feats.allow_own || !mir.needs_drop(&p.ty), "Own<T> drops"),
        MirNode::Stmt(_) => None,
        MirNode::Expr(e) => type_denial(&e.ty, feats).map(|w| format!("{w} (`{:?}`)", e.ty)).or_else(|| match &e.kind {
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => deny(feats.allow_own, "Own<T> boxes"),
            MirExprKind::DecLit(_) => deny(feats.allow_decimal, "Decimal"),
            MirExprKind::Str(_) => deny(feats.allow_string, "String"),
            MirExprKind::Call { callee: s, .. } | MirExprKind::Runtime { symbol: s, .. } if is_hash_fn(s) => deny(feats.allow_hash, "structural `hash`"),
            MirExprKind::Runtime { symbol, .. } if symbol.starts_with("sal_rt_str_") => deny(feats.allow_string, "String"),
            MirExprKind::Runtime { symbol, .. } if symbol.starts_with("sal_rt_dec_") => deny(feats.allow_decimal, "Decimal"),
            MirExprKind::Runtime { symbol, .. } => deny(feats.allow_containers, &format!("runtime builtin `{symbol}`")),
            _ => None,
        }),
    }
}

/// The direct callees of `f` (user functions and externs).
// @sace-calls walk_block
fn callees(f: &MirFunction) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    walk_block(&f.body, &mut |node| {
        if let MirNode::Expr(MirExpr { kind: MirExprKind::Call { callee, .. }, .. }) = node {
            out.insert(callee.as_str());
        }
    });
    out
}

/// The first function on a call-graph cycle reachable from `node` (`state`: `true` while on the
/// DFS stack, `false` once finished).
fn on_cycle<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>, node: &'a str, state: &mut BTreeMap<&'a str, bool>) -> Option<&'a str> {
    if let Some(&on_stack) = state.get(node) {
        return on_stack.then_some(node);
    }
    state.insert(node, true);
    let found = graph.get(node).into_iter().flatten().find_map(|&next| on_cycle(graph, next, state));
    state.insert(node, false);
    found
}

/// A function on a call-graph cycle (deterministic: first found in name order), if any.
// @sace-calls callees
// @sace-calls on_cycle
fn recursive_fn(mir: &MirModule) -> Option<&str> {
    let graph: BTreeMap<&str, BTreeSet<&str>> = mir.functions.iter().map(|f| (f.name.as_str(), callees(f))).collect();
    let mut state = BTreeMap::new();
    graph.keys().find_map(|&root| on_cycle(&graph, root, &mut state))
}

/// Fail closed on the first construct of `mir` outside `feats`: `unit` bases, aggregate fields, payload
/// choices, externs, signatures, locals, statements, expressions, purity, and recursion.
// @sace-calls gate_ty
// @sace-calls node_denial
// @sace-calls is_hash_fn
// @sace-calls recursive_fn
// @sace-calls walk_block
pub(crate) fn gate_mir(mir: &MirModule, target: &'static str, feats: &MirTargetFeatures) -> Result<(), EmitError> {
    for (name, ty) in &mir.units {
        gate_ty(ty, &format!("unit `{name}`"), target, feats)?;
    }
    for r in mir.records.values() {
        r.fields.iter().try_for_each(|f| gate_ty(&f.ty, &format!("record `{}`", r.name), target, feats))?;
    }
    for c in mir.choices.values() {
        if !feats.allow_choice_payload && c.variants.iter().any(|v| !v.fields.is_empty()) {
            return Err(unsupported(target, format!("payload choice `{}`", c.name)));
        }
        let mut fields = c.variants.iter().flat_map(|v| &v.fields);
        fields.try_for_each(|f| gate_ty(&f.ty, &format!("choice `{}`", c.name), target, feats))?;
    }
    for e in &mir.externs {
        let at = format!("extern function `{}`", e.name);
        match (is_hash_fn(&e.name), feats.allow_hash, feats.allow_externs) {
            (true, false, _) => return Err(unsupported(target, format!("structural `hash` ({at})"))),
            (false, _, false) => return Err(unsupported(target, at)),
            (true, true, _) => {}
            (false, _, true) => e.params.iter().map(|p| &p.ty).chain([&e.ret]).try_for_each(|t| gate_ty(t, &at, target, feats))?,
        }
    }
    for f in &mir.functions {
        let at = format!("function `{}`", f.name);
        if !feats.allow_impure && !f.pure {
            return Err(unsupported(target, format!("effectful {at}")));
        }
        f.params.iter().map(|p| &p.ty).chain([&f.ret]).try_for_each(|t| gate_ty(t, &at, target, feats))?;
        let mut found: Option<String> = None;
        walk_block(&f.body, &mut |node| {
            if found.is_none() {
                found = node_denial(mir, node, feats);
            }
        });
        if let Some(why) = found {
            return Err(unsupported(target, format!("{why} in {at}")));
        }
    }
    match recursive_fn(mir) {
        Some(name) if !feats.allow_recursion => Err(unsupported(target, format!("recursive function `{name}`"))),
        _ => Ok(()),
    }
}

/// The by-value record (`false`) / choice (`true`) a field of type `ty` must be declared after.
fn value_dep(ty: &MirType) -> Option<(&str, bool)> {
    match ty {
        MirType::Record(n) => Some((n.as_str(), false)),
        MirType::Choice(n) => Some((n.as_str(), true)),
        MirType::Array(elem, _) => value_dep(elem),
        _ => None,
    }
}

// @sace-calls value_dep
fn visit_type<'m>(mir: &'m MirModule, name: &'m str, is_choice: bool, seen: &mut BTreeSet<&'m str>, order: &mut Vec<(&'m str, bool)>) {
    if !seen.insert(name) {
        return;
    }
    let record_fields = mir.records.get(name).filter(|_| !is_choice).into_iter().flat_map(|r| &r.fields);
    let choice_fields = mir.choices.get(name).filter(|_| is_choice).into_iter().flat_map(|c| &c.variants).flat_map(|v| &v.fields);
    for (dep, dep_choice) in record_fields.chain(choice_fields).filter_map(|f| value_dep(&f.ty)) {
        visit_type(mir, dep, dep_choice, seen, order);
    }
    order.push((name, is_choice));
}

/// Every record / choice as `(name, is_choice)`, each after the types it holds by value
/// (deterministic: roots in name order) — the declaration order C11, WGSL, and ST need.
// @sace-calls visit_type
pub(crate) fn topo_type_order(mir: &MirModule) -> Vec<(&str, bool)> {
    let mut roots: Vec<(&str, bool)> = mir.records.keys().map(|n| (n.as_str(), false)).collect();
    roots.extend(mir.choices.keys().map(|n| (n.as_str(), true)));
    roots.sort_unstable();
    let (mut seen, mut order) = (BTreeSet::new(), Vec::with_capacity(roots.len()));
    for (name, is_choice) in roots {
        visit_type(mir, name, is_choice, &mut seen, &mut order);
    }
    order
}

/// Structural-hash externs `mir` declares or calls (same contract as `p112::strip_hash_externs`).
// @sace-calls walk_module
// @sace-calls is_hash_fn
pub(crate) fn mir_hash_use(mir: &MirModule) -> HashUse {
    let mut used: BTreeSet<&str> = mir.externs.iter().map(|e| e.name.as_str()).filter(|n| is_hash_fn(n)).collect();
    walk_module(mir, &mut |node| {
        if let MirNode::Expr(MirExpr { kind: MirExprKind::Call { callee, .. } | MirExprKind::Runtime { symbol: callee, .. }, .. }) = node
            && is_hash_fn(callee)
        {
            used.insert(callee.as_str());
        }
    });
    HashUse { mix: !used.is_empty(), dec: used.contains(DEC_HASH) }
}

/// `true` if any declaration, signature, local, or expression of `mir` holds a `Decimal`.
// @sace-calls walk_module
// @sace-calls contains_decimal
pub(crate) fn mir_uses_decimal(mir: &MirModule) -> bool {
    let fields = mir.records.values().flat_map(|r| &r.fields).chain(mir.choices.values().flat_map(|c| &c.variants).flat_map(|v| &v.fields));
    let sigs = mir.functions.iter().flat_map(|f| f.params.iter().map(|p| &p.ty).chain([&f.ret]));
    let externs = mir.externs.iter().flat_map(|e| e.params.iter().map(|p| &p.ty).chain([&e.ret]));
    let mut uses = fields.map(|f| &f.ty).chain(sigs).chain(externs).any(|t| mir.contains_decimal(t));
    walk_module(mir, &mut |node| {
        uses |= match node {
            MirNode::Stmt(MirStmt::Let { ty, .. }) => mir.contains_decimal(ty),
            MirNode::Expr(e) => mir.contains_decimal(&e.ty) || matches!(&e.kind, MirExprKind::DecLit(_)),
            MirNode::Stmt(_) => false,
        };
    });
    uses
}

fn is_view_ty(ty: &MirType) -> bool { matches!(ty, MirType::Slice(_) | MirType::StrSlice) }

/// `true` if `mir` performs a `Slice` / `StrSlice` view operation or passes a view around.
// @sace-calls walk_module
// @sace-calls is_view_ty
pub(crate) fn mir_uses_views(mir: &MirModule) -> bool {
    let mut uses = mir.functions.iter().flat_map(|f| f.params.iter().map(|p| &p.ty).chain([&f.ret])).any(is_view_ty);
    walk_module(mir, &mut |node| {
        uses |= matches!(node, MirNode::Expr(MirExpr { kind: MirExprKind::View { .. }, .. }))
            || matches!(node, MirNode::Stmt(MirStmt::Let { ty, .. }) if is_view_ty(ty));
    });
    uses
}

/// Native identifier for a `SAL-MIR` function / record / choice name: qualified `a::b` names
/// become `sal_ns_1a1b` exactly as the SAL-MIR / LLVM linkers mangle.
// @sace-calls mangle_symbol
pub(crate) fn mir_ident_mangle(name: &str) -> String { sal_mir::mir::mangle_symbol(name) }

#[cfg(test)]
mod tests {
    use super::*;
    use sal_mir::mir::{MirExtern, MirParam, TRAP_ASSERT, TRAP_BOUNDS, is_trap_code, lower_test_fns_to_mir};
    use sal_core::numeric::IntWidth;

    const ALL: MirTargetFeatures = MirTargetFeatures {
        allow_128bit: true, allow_64bit: true, allow_decimal: true, allow_string: true, allow_bytes: true, allow_choice_payload: true, allow_match: true, allow_recursion: true,
        allow_impure: true, allow_hash: true, allow_slice_scalar: true, allow_slice_agg: true, allow_own: true, allow_containers: true, allow_externs: true,
    };

    fn checked(src: &str) -> Result<Module, String> {
        let module = sal_core::parse_module(src).map_err(|e| format!("parse: {e}"))?;
        sal_core::check_module(&module).map(|()| module).map_err(|e| format!("check: {e}"))
    }

    fn mir(src: &str) -> Result<MirModule, String> { lower_for_emit(&checked(src)?, "c").map_err(|e| e.to_string()) }

    fn denied(mir: &MirModule, feats: MirTargetFeatures) -> String { gate_mir(mir, "wgsl", &feats).err().map_or_else(String::new, |e| e.to_string()) }

    fn word_extern(name: &str) -> MirExtern { MirExtern { name: name.into(), params: Vec::new(), ret: MirType::Int(IntWidth::Int64) } }

    #[test]
    fn front_door_and_gate_fail_closed_per_feature() -> Result<(), String> {
        let iface = lower_for_emit(&checked("interface Clock\n  function now() returns Int\nend\n")?, "st");
        assert!(matches!(iface, Err(EmitError::Unsupported { target: "st", ref construct }) if construct.contains("interface")));
        let secret = lower_for_emit(&checked("record R\n  k: Secret<Int>\nend\n")?, "js");
        assert!(matches!(secret, Err(EmitError::Unsupported { target: "js", ref construct }) if construct.contains("Secret")));
        let src = "choice Ev\n  Empty\n  Click(x: Int)\nend\nfunction fact(n: Int) returns Int\n  match Click(x: n)\n    case Click(x)\n      if x <= 1\n        return 1\n      end\n      return x * fact(x - 1)\n    case Empty\n      return 0\n  end\nend\n";
        let mut m = mir(src)?;
        assert_eq!(gate_mir(&m, "c", &ALL), Ok(()));
        assert!(denied(&m, MirTargetFeatures { allow_64bit: false, ..ALL }).contains("64-bit"));
        assert!(denied(&m, MirTargetFeatures { allow_choice_payload: false, ..ALL }).contains("payload choice `Ev`"));
        assert!(denied(&m, MirTargetFeatures { allow_match: false, ..ALL }).contains("match"));
        assert!(denied(&m, MirTargetFeatures { allow_recursion: false, ..ALL }).contains("recursive function `fact`"));
        m.functions.iter_mut().for_each(|f| f.pure = false);
        assert!(denied(&m, MirTargetFeatures { allow_impure: false, ..ALL }).contains("effectful function `fact`"));
        m.externs.push(word_extern("sal_rt_hash_mix"));
        assert!(denied(&m, MirTargetFeatures { allow_hash: false, ..ALL }).contains("structural `hash`"));
        let parsed = sal_core::parse_module("unit Bad: List<Int>\nfunction z() returns Int\n  return 0\nend\n").map_err(|e| e.to_string())?;
        let units = lower_for_emit(&parsed, "c").map_err(|e| e.to_string())?;
        assert!(denied(&units, MirTargetFeatures { allow_containers: false, ..ALL }).contains("unit `Bad`"));
        let rt = |symbol: &str| MirStmt::Expr(MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Runtime { symbol: symbol.into(), args: Vec::new(), check_error: false }));
        m.externs.clear();
        m.functions.iter_mut().for_each(|f| f.body = vec![rt(DEC_HASH)]);
        assert!(denied(&m, MirTargetFeatures { allow_hash: false, ..ALL }).contains("structural `hash`"));
        m.functions.iter_mut().for_each(|f| f.body = vec![rt("sal_rt_str_len")]);
        assert!(denied(&m, MirTargetFeatures { allow_string: false, ..ALL }).contains("String"));
        assert_eq!(gate_mir(&m, "c", &MirTargetFeatures { allow_containers: false, ..ALL }), Ok(()));
        Ok(())
    }

    #[test]
    fn type_order_hash_decimal_view_and_mangle_scans() -> Result<(), String> {
        let types = mir("record A\n  b: B\n  c: C\nend\nrecord B\n  x: Int\nend\nchoice C\n  Red\n  Green\nend\n")?;
        assert_eq!(topo_type_order(&types), [("B", false), ("C", true), ("A", false)]);
        let mut m = mir("function add(a: Int, b: Int) returns Int\n  return a + b\nend\nfunction yes() returns Bool\n  return true\nend\n")?;
        assert!(!mir_hash_use(&m).mix && !mir_uses_decimal(&m) && !mir_uses_views(&m));
        m.externs.push(word_extern(DEC_HASH));
        assert!(mir_hash_use(&m).mix && mir_hash_use(&m).dec);
        assert!(mir_uses_decimal(&mir("function d(a: Decimal) returns Decimal\n  return a\nend\n")?));
        let slice = MirType::Slice(Box::new(MirType::Int(IntWidth::Int64)));
        m.functions.iter_mut().for_each(|f| f.params.push(MirParam { name: "s".into(), ty: slice.clone(), mode: sal_core::ast::ParamMode::Read }));
        assert!(mir_uses_views(&m));
        assert_eq!((mir_ident_mangle("a::b").as_str(), mir_ident_mangle("plain").as_str()), ("sal_ns_1a1b", "plain"));
        Ok(())
    }

    #[test]
    fn test_items_lower_to_mir_functions_trapping_with_trap_assert() -> Result<(), String> {
        let src = "function add(a: Int, b: Int) returns Int\n  return a + b\nend\ntest \"adds\"\n  assertEq(add(2, 3), 5)\n  assert(add(1, 1) == 2)\nend\n";
        let (m, names) = lower_test_fns_to_mir(&checked(src)?).map_err(|e| e.to_string())?;
        assert_eq!(names, ["adds"]);
        let fns: BTreeSet<&str> = m.functions.iter().map(|f| f.name.as_str()).collect();
        assert_eq!(fns.into_iter().collect::<Vec<_>>(), ["__sal_test#0", "add"]);
        let mut codes = BTreeSet::new();
        walk_module(&m, &mut |node| if let MirNode::Stmt(MirStmt::TrapIf { code, .. }) = node { codes.insert(*code); });
        assert_eq!(codes.into_iter().collect::<Vec<_>>(), [TRAP_ASSERT]);
        assert!(is_trap_code(TRAP_BOUNDS) && is_trap_code(TRAP_ASSERT) && !is_trap_code(0) && !is_trap_code(7));
        Ok(())
    }
}
