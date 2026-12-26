//! Shared `SAL-MIR` scaffolding for the seven source emitters: allocation-free MIR walkers
//! ([`walk_block`], [`walk_expr`], [`walk_module`]), lexical Kahn topological ordering
//! ([`kahn_order`], [`topo_type_order`], [`topo_fn_order`]), place-path extraction
//! ([`mir_place_path`], [`mir_local_path`], [`mir_root_local`]), fail-closed lowering
//! ([`lower_for_emit`]), feature scans ([`mir_hash_use`], [`mir_uses_decimal`],
//! [`mir_uses_views`], [`mir_uses_text`]), and [`mir_ident_mangle`].

#![forbid(unsafe_code)]

use super::EmitError;
use super::common::unsupported;
use super::p111_walk::node_types;
use super::p112::{DEC_HASH, HashUse, walk_fn};
use sal_core::ast::{Item, Module, TypeExpr};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) use super::mir_gate::{HEAP_WHY, MirTargetFeatures, check_mir_aliasing, gate_mir};

/// The structural-hash externs monomorphization declares (`p112::attach_hash_helpers` defines them).
pub(crate) const HASH_EXTERNS: [&str; 3] = ["sal_rt_hash_init", "sal_rt_hash_mix", DEC_HASH];

/// `true` for any structural-hash runtime helper.
pub(crate) fn is_hash_fn(name: &str) -> bool { HASH_EXTERNS.contains(&name) }

/// One node visited by [`walk_block`] / [`walk_expr`] (pre-order, source order).
#[derive(Clone, Copy)]
pub(crate) enum MirNode<'a> {
    Stmt(&'a MirStmt),
    Expr(&'a MirExpr),
}

/// Visits every statement and expression of `body` (allocation-free, pre-order, source order).
// @sace-calls walk_stmt
pub(crate) fn walk_block<'a>(body: &'a [MirStmt], visit: &mut dyn FnMut(MirNode<'a>)) {
    body.iter().for_each(|stmt| walk_stmt(stmt, visit));
}

/// Visits `stmt` and all of its nested expressions and blocks.
// @sace-calls walk_expr
// @sace-calls walk_block
pub(crate) fn walk_stmt<'a>(stmt: &'a MirStmt, visit: &mut dyn FnMut(MirNode<'a>)) {
    visit(MirNode::Stmt(stmt));
    match stmt {
        MirStmt::Let { value: e, .. }
        | MirStmt::Assign { value: e, .. }
        | MirStmt::TrapIf { cond: e, .. }
        | MirStmt::Expr(e)
        | MirStmt::Return(Some(e)) => walk_expr(e, visit),
        MirStmt::If { cond, then_body, else_body } => {
            walk_expr(cond, visit);
            walk_block(then_body, visit);
            walk_block(else_body, visit);
        }
        MirStmt::While { cond, body } => {
            walk_expr(cond, visit);
            walk_block(body, visit);
        }
        MirStmt::ForRange { start, end, body, .. } => {
            walk_expr(start, visit);
            walk_expr(end, visit);
            walk_block(body, visit);
        }
        MirStmt::ArraySet { index, value, .. } => {
            walk_expr(index, visit);
            walk_expr(value, visit);
        }
        MirStmt::Match { scrutinee, arms } => {
            walk_expr(scrutinee, visit);
            arms.iter().for_each(|arm| walk_block(&arm.body, visit));
        }
        MirStmt::Break | MirStmt::Continue | MirStmt::Return(None) | MirStmt::Drop(_) => {}
    }
}

/// Visits `expr` and all of its child value expressions (allocation-free, pre-order).
pub(crate) fn walk_expr<'a>(expr: &'a MirExpr, visit: &mut dyn FnMut(MirNode<'a>)) {
    visit(MirNode::Expr(expr));
    match &expr.kind {
        MirExprKind::Field { base: e, .. }
        | MirExprKind::Unary { operand: e, .. }
        | MirExprKind::Cast(e)
        | MirExprKind::BitCount(_, e)
        | MirExprKind::OwnNew(e)
        | MirExprKind::Unbox { boxed: e, .. }
        | MirExprKind::DeepClone(e) => walk_expr(e, visit),
        MirExprKind::Binary { lhs: a, rhs: b, .. }
        | MirExprKind::ArrayGet { array: a, index: b }
        | MirExprKind::Rotate { value: a, count: b, .. }
        | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => {
            walk_expr(a, visit);
            walk_expr(b, visit);
        }
        MirExprKind::Call { args, .. } => args.iter().for_each(|a| if let MirArg::Value(v) = a { walk_expr(v, visit); }),
        MirExprKind::Runtime { args, .. } | MirExprKind::ArrayLit(args) | MirExprKind::View { args, .. } | MirExprKind::FloatMath { args, .. } => {
            args.iter().for_each(|a| walk_expr(a, visit));
        }
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
            fields.iter().for_each(|(_, v)| walk_expr(v, visit));
        }
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_)
        | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero | MirExprKind::Local(_) => {}
    }
}

/// Visits every statement and expression of every function body in `mir`.
// @sace-calls walk_block
pub(crate) fn walk_module<'a>(mir: &'a MirModule, visit: &mut dyn FnMut(MirNode<'a>)) {
    mir.functions.iter().for_each(|f| walk_block(&f.body, visit));
}

/// `x.a.b` as `["x", "a", "b"]` when `e` reads a local place.
pub(crate) fn mir_place_path(e: &MirExpr) -> Option<Vec<&str>> {
    match &e.kind {
        MirExprKind::Local(local) => Some(vec![local.as_str()]),
        MirExprKind::Field { base, field } => {
            let mut path = mir_place_path(base)?;
            path.push(field.as_str());
            Some(path)
        }
        _ => None,
    }
}

/// `x.a.b` as `("x", ["a", "b"])` when `e` reads a local place.
pub(crate) fn mir_local_path(e: &MirExpr) -> Option<(&str, Vec<&str>)> {
    match &e.kind {
        MirExprKind::Local(l) => Some((l.as_str(), Vec::new())),
        MirExprKind::Field { base, field } => mir_local_path(base).map(|(l, mut fs)| {
            fs.push(field.as_str());
            (l, fs)
        }),
        _ => None,
    }
}

/// The root local of a place expression (`"a"` of `a.b.c`).
pub(crate) fn mir_root_local(e: &MirExpr) -> Option<&str> {
    match &e.kind {
        MirExprKind::Local(n) => Some(n.as_str()),
        MirExprKind::Field { base, .. } => mir_root_local(base),
        _ => None,
    }
}

fn mentions_secret(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Named(_) => false,
        TypeExpr::Generic { name, args } => name == "Secret" || args.iter().any(mentions_secret),
        TypeExpr::Array { elem, .. } => mentions_secret(elem),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().any(|p| mentions_secret(&p.ty)) || mentions_secret(ret)
        }
    }
}

/// The first `Secret<T>` written in a declaration, signature, `let`, cast, call type argument,
/// `secret(...)` call, or closure signature (closure bodies included) of `module`.
// @sace-calls walk_fn
// @sace-calls mentions_secret
// @sace-calls node_types
fn find_secret(module: &Module) -> Option<String> {
    let user_secret = module.items.iter().any(|item| matches!(item, Item::Fn(f) if f.sig.name == "secret"));
    let check = |ty: &TypeExpr| mentions_secret(ty).then(|| ty.to_string());
    for item in &module.items {
        match item {
            Item::Record(r) => {
                if let Some(t) = r.fields.iter().find_map(|f| check(&f.ty)) { return Some(t); }
            }
            Item::Choice(c) => {
                if let Some(t) = c.variants.iter().flat_map(|v| &v.fields).find_map(|f| check(&f.ty)) { return Some(t); }
            }
            Item::Unit(u) => {
                if let Some(t) = check(&u.base) { return Some(t); }
            }
            Item::TypeAlias(ta) => {
                if let Some(t) = check(&ta.base) { return Some(t); }
            }
            Item::ExternFn(sig) => {
                if let Some(t) = sig.params.iter().map(|p| &p.ty).chain([&sig.ret]).find_map(check) { return Some(t); }
            }
            Item::Fn(f) => {
                if let Some(t) = f.sig.params.iter().map(|p| &p.ty).chain([&f.sig.ret]).find_map(check) { return Some(t); }
                let mut found = None;
                walk_fn(f, &mut |node| {
                    if found.is_some() { return; }
                    if !user_secret
                        && matches!(node, super::p111_walk::Node::Expr(sal_core::ast::Expr::Call { callee, .. }) if callee == "secret")
                    {
                        found = Some("secret(...)".to_string());
                    } else {
                        found = node_types(node).into_iter().find_map(check);
                    }
                });
                if found.is_some() { return found; }
            }
            Item::Interface(_) | Item::Test(_) | Item::Law(_) | Item::Use(_) | Item::Global(_) => {}
        }
    }
    None
}

/// Fail-closed `SAL-MIR` front door for `target`: rejects `interface` items and `Secret<T>` (host
/// code cannot enforce information flow; only C11 scrubs, at each `Drop`), then lowers it all.
// @sace-calls find_secret
// @sace-calls lower_module_to_mir
// @sace-calls unsupported
pub(crate) fn lower_for_emit(module: &Module, target: &'static str) -> Result<MirModule, EmitError> {
    let module = sal_core::TargetId::parse_keyword(target).map_or(std::borrow::Cow::Borrowed(module), |t| sal_core::resolve_module_for_target_cow(module, t));
    if let Some(Item::Interface(i)) = module.items.iter().find(|i| matches!(i, Item::Interface(_))) {
        return Err(unsupported(target, format!("interface `{}`", i.name)));
    }
    if let Some(ty) = find_secret(&module).filter(|_| target != "c") {
        return Err(unsupported(target, format!("`{ty}`: Secret values")));
    }
    sal_mir::mir::lower_module_to_mir(&module, None).map_err(|e| unsupported(target, e.to_string()))
}

/// Direct function callees of `f`.
// @sace-calls walk_block
pub(crate) fn fn_callees(f: &MirFunction) -> BTreeSet<&str> {
    let mut out = BTreeSet::new();
    walk_block(&f.body, &mut |node| {
        if let MirNode::Expr(MirExpr { kind: MirExprKind::Call { callee, .. }, .. }) = node {
            out.insert(callee.as_str());
        }
    });
    out
}

/// Kahn's algorithm over `graph` (`node -> dependencies`), always taking the lexically first
/// ready node (`deps` outside `graph` ignored); `None` on any cycle (including self-loops).
pub(crate) fn kahn_order<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>) -> Option<Vec<&'a str>> {
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut pending: BTreeMap<&str, usize> = BTreeMap::new();
    for (&name, deps) in graph {
        let mut count = 0usize;
        for &dep in deps.iter().filter(|d| graph.contains_key(*d)) {
            users.entry(dep).or_default().push(name);
            count += 1;
        }
        pending.insert(name, count);
    }
    let mut ready: BTreeSet<&str> = pending.iter().filter(|(_, n)| **n == 0).map(|(&k, _)| k).collect();
    let mut order = Vec::with_capacity(graph.len());
    while let Some(name) = ready.pop_first() {
        order.push(name);
        for user in users.remove(name).into_iter().flatten() {
            if let Some(n) = pending.get_mut(user) {
                *n -= 1;
                if *n == 0 {
                    ready.insert(user);
                }
            }
        }
    }
    (order.len() == graph.len()).then_some(order)
}

fn collect_value_deps<'a>(ty: &'a MirType, out: &mut BTreeSet<&'a str>) {
    match ty {
        MirType::Record(n) | MirType::Choice(n) => {
            out.insert(n.as_str());
        }
        MirType::Array(elem, _) => collect_value_deps(elem, out),
        _ => {}
    }
}

/// Every record / choice as `(name, is_choice)` in lexical Kahn dependency order (each after the
/// types it holds by value), failing closed with `"cyclic type"` on a by-value cycle.
// @sace-calls collect_value_deps
// @sace-calls kahn_order
// @sace-calls unsupported
pub(crate) fn topo_type_order<'m>(mir: &'m MirModule, target: &'static str) -> Result<Vec<(&'m str, bool)>, EmitError> {
    let mut graph: BTreeMap<&'m str, BTreeSet<&'m str>> = BTreeMap::new();
    for r in mir.records.values() {
        let deps = graph.entry(r.name.as_str()).or_default();
        r.fields.iter().for_each(|f| collect_value_deps(&f.ty, deps));
    }
    for c in mir.choices.values() {
        let deps = graph.entry(c.name.as_str()).or_default();
        c.variants.iter().flat_map(|v| &v.fields).for_each(|f| collect_value_deps(&f.ty, deps));
    }
    let ordered = kahn_order(&graph).ok_or_else(|| unsupported(target, "cyclic type"))?;
    Ok(ordered.into_iter().map(|n| (n, mir.choices.contains_key(n))).collect())
}

/// Functions callee-first in lexical Kahn order, failing closed with `"recursive call"` on cycles.
// @sace-calls fn_callees
// @sace-calls kahn_order
// @sace-calls unsupported
pub(crate) fn topo_fn_order<'m>(mir: &'m MirModule, target: &'static str) -> Result<Vec<&'m MirFunction>, EmitError> {
    let by_name: BTreeMap<&str, &MirFunction> = mir.functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let graph: BTreeMap<&str, BTreeSet<&str>> = by_name.iter().map(|(&n, f)| (n, fn_callees(f))).collect();
    let order = kahn_order(&graph).ok_or_else(|| unsupported(target, "recursive call"))?;
    Ok(order.into_iter().filter_map(|name| by_name.get(name).copied()).collect())
}

/// Structural-hash externs `mir` declares or calls.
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

fn is_view_ty(ty: &MirType) -> bool {
    match ty {
        MirType::Slice(_) | MirType::StrSlice => true,
        MirType::Array(e, _) | MirType::Own(e) => is_view_ty(e),
        MirType::Container(_, args) => args.iter().any(is_view_ty),
        _ => false,
    }
}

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

/// `true` if any function in `mir` calls a UTF-8 text runtime builtin (`sal_rt_str_*`).
// @sace-calls walk_module
pub(crate) fn mir_uses_text(mir: &MirModule) -> bool {
    let mut uses = false;
    walk_module(mir, &mut |node| {
        uses |= matches!(node, MirNode::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) if symbol.starts_with("sal_rt_str_"));
    });
    uses
}

/// Namespaced `SAL-MIR` identifier mangling: plain identifiers stay untouched; qualified names
/// become `sal_ns_1a1b` exactly as the SAL-MIR / LLVM linkers mangle.
// @sace-calls mangle_symbol
pub(crate) fn mir_ident_mangle(name: &str) -> String {
    sal_mir::mir::mangle_symbol(name)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sal_core::numeric::IntWidth;
    use sal_core::targets::{BuiltinSupport, TargetId};
    use sal_mir::mir::{MirExtern, MirParam, TRAP_ASSERT, TRAP_BOUNDS, is_trap_code, lower_test_fns_to_mir};

    const ALL: MirTargetFeatures = MirTargetFeatures::from_target(TargetId::Native);

    fn checked(src: &str) -> Result<Module, String> {
        let m = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        sal_core::check_module(&m).map_err(|e| e.to_string())?;
        Ok(m)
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
        assert!(denied(&m, MirTargetFeatures { allow_string: false, builtins: BuiltinSupport { all: false, string_view: false, decimal: true, string_concat: false }, ..ALL }).contains("String"));
        assert_eq!(gate_mir(&m, "c", &MirTargetFeatures { allow_containers: false, ..ALL }), Ok(()));
        Ok(())
    }

    #[test]
    fn type_order_hash_decimal_view_and_mangle_scans() -> Result<(), String> {
        let types = mir("record A\n  b: B\n  c: C\nend\nrecord B\n  x: Int\nend\nchoice C\n  Red\n  Green\nend\n")?;
        assert_eq!(topo_type_order(&types, "c").map_err(|e| e.to_string())?, [("B", false), ("C", true), ("A", false)]);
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
