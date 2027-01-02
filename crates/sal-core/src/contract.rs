mod canonical;

use crate::ast::{AstChild, ContractClause, Expr, Item, MatchArm, Module, Stmt, TypeExpr, Visibility};
use crate::builtins::types::is_builtin_type_name;
use crate::checker::targets::{CapabilityTier, TargetCompat, TargetId, analyze_module_targets};
use crate::parser::{format_expr, format_fn_sig};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum SymbolRefKind {
    Calls,
    TypeRef,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct SymbolRef {
    pub name: String,
    pub kind: SymbolRefKind,
}

/// Derived resource and portability facts for a symbol and its dependency closure.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default)]
#[allow(clippy::struct_excessive_bools)] // Independent wire-format facts, not a state machine.
pub struct ResourceFacts {
    pub may_alloc: bool,
    /// Declares an `io` or `net` effect, so a call may block or suspend.
    pub may_suspend: bool,
    pub uses_decimal: bool,
    pub uses_ffi: bool,
    /// Participates in a direct or mutual call cycle.
    pub is_recursive: bool,
    pub capability_tier: CapabilityTier,
    /// Targets that can compile the symbol, in canonical [`TargetId`] order.
    pub compatible_targets: Vec<TargetId>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolContract {
    pub surface: String,
    pub hash: String,
    /// Derived from the dependency closure; never part of `hash`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub resource_facts: Option<ResourceFacts>,
    /// Per-target resource facts for functions with `target(...)` overrides; never part of `hash`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub target_resource_facts: BTreeMap<TargetId, ResourceFacts>,
    /// Per-target verdicts with reason codes; never part of `hash`.
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub target_compat: BTreeMap<TargetId, TargetCompat>,
    /// Reserved for Phase 4 optimization dependencies (inlining, regions, specialization).
    /// Never part of `hash`, so an optimization-only change keeps the semantic contract.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub opt_deps: Vec<String>,
}

/// `<a,b>` for a generic declaration; empty (and hash-neutral) for non-generic ones.
fn type_param_list(params: &[String]) -> String {
    if params.is_empty() { String::new() } else { format!("<{}>", params.join(",")) }
}

/// Extract the canonical signature/contract of a SAL symbol (strictly excluding function body).
// @sace-calls type_param_list
// @sace-calls fn_type_suffix
pub fn extract_contract(item: &Item) -> SymbolContract {
    let surface = match item {
        Item::Unit(u) => {
            let must = if u.is_must { "must " } else { "" };
            let tparams = type_param_list(&u.type_params);
            if u.is_affine {
                let delta = u.delta.as_ref().map(|d| format!(" delta {d}")).unwrap_or_default();
                format!("{must}affine unit {}{tparams}:{}{delta}", u.name, u.base)
            } else if u.is_derived {
                format!("{must}unit {}{tparams}={}", u.name, u.base)
            } else {
                format!("{must}unit {}{tparams}:{}", u.name, u.base)
            }
        }
        Item::TypeAlias(t) => match &t.predicate {
            Some(pred) => format!("type {}{}={} where {}", t.name, type_param_list(&t.type_params), t.base, format_expr(pred)),
            None => format!("type {}{}={}", t.name, type_param_list(&t.type_params), t.base),
        },
        Item::Record(r) => {
            let k = r.keyword_prefix();
            let fields: Vec<String> = r
                .fields
                .iter()
                .map(|f| {
                    let p = if f.is_private { "private " } else { "" };
                    let g = if f.is_ghost { "ghost " } else { "" };
                    format!("{p}{g}{}:{}", f.name, f.ty)
                })
                .collect();
            let mut s = format!("{k} {}{}({})", r.name, type_param_list(&r.type_params), fields.join(","));
            for (inv, _) in &r.invariants {
                s.push_str(" invariant ");
                s.push_str(&format_expr(inv));
            }
            s
        }
        Item::Choice(c) => {
            let k = if c.is_must {
                "must choice"
            } else if c.is_ghost {
                "ghost choice"
            } else {
                "choice"
            };
            let variants: Vec<String> = c
                .variants
                .iter()
                .map(|v| {
                    let fs: Vec<String> = v
                        .fields
                        .iter()
                        .map(|f| format!("{}:{}", f.name, f.ty))
                        .collect();
                    format!("{}({})", v.name, fs.join(","))
                })
                .collect();
            format!("{k} {}{}[{}]", c.name, type_param_list(&c.type_params), variants.join("|"))
        }
        Item::Fn(f) => {
            let mut s = match &f.export_name {
                Some(c_name) => format!("export {c_name:?} {}", format_fn_sig(&f.sig)),
                None => format_fn_sig(&f.sig),
            };
            for clause in &f.contracts {
                match clause {
                    ContractClause::Requires(e, _) => {
                        s.push_str(" requires ");
                        s.push_str(&format_expr(e));
                    }
                    ContractClause::Ensures(e, _) => {
                        s.push_str(" ensures ");
                        s.push_str(&format_expr(e));
                    }
                    ContractClause::Decreases(e, _) => {
                        s.push_str(" decreases ");
                        s.push_str(&format_expr(e));
                    }
                }
            }
            for g in &f.guarantees {
                s.push(' ');
                s.push_str(&g.to_string());
            }
            s
        }
        Item::ExternFn(sig) => match &sig.link_name {
            Some(c_name) => format!("extern {c_name:?} {}", format_fn_sig(sig)),
            None => format!("extern {}", format_fn_sig(sig)),
        },
        Item::Test(t) => format!("test {:?} effects {}", t.name, t.effects),
        Item::Law(_) | Item::Use(_) => crate::parser::pretty_print_item(item),
        Item::Global(g) => {
            let kw = if g.is_thread_local { "thread_local" } else { "global" };
            format!("{kw} var {}:{}", g.name, g.ty)
        }
        Item::Const(c) => match &c.ty {
            Some(ty) => format!("const {}:{ty}={}", c.name, format_expr(&c.value)),
            None => format!("const {}={}", c.name, format_expr(&c.value)),
        },
        Item::Flags(f) => {
            let members: Vec<String> = f
                .members
                .iter()
                .map(|m| format!("{}={}", m.name, format_expr(&m.value)))
                .collect();
            match &f.backing {
                Some(ty) => format!("flags {}:{ty}[{}]", f.name, members.join(",")),
                None => format!("flags {}[{}]", f.name, members.join(",")),
            }
        }
    };
    // Function types again, fully delimited: `Display` leaves curried effects ambiguous.
    let surface = surface + &canonical::fn_type_suffix(item);
    // Top-level public items keep their historical surface (and hash).
    let surface = match (item.visibility(), item.namespace_path()) {
        (Visibility::Public, []) => surface,
        (visibility, path) => format!("{visibility} namespace {} {surface}", path.join(".")),
    };
    let digest = Sha256::digest(format!("sal\0{surface}").as_bytes());
    let mut hash = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hash, "{b:02x}");
    }
    SymbolContract {
        surface,
        hash,
        resource_facts: None,
        target_resource_facts: BTreeMap::new(),
        target_compat: BTreeMap::new(),
        opt_deps: Vec::new(),
    }
}

/// Extract contracts for every item of `module`, in item order, with derived resource facts.
///
/// `surface` and `hash` are identical to [`extract_contract`] for the same item.
#[must_use]
pub fn extract_module_contracts(module: &Module) -> Vec<SymbolContract> {
    let report = analyze_module_targets(module);
    module
        .items
        .iter()
        .map(|item| {
            let mut contract = extract_contract(item);
            if let Some(symbol) = report.for_item(item) {
                contract.resource_facts = Some(symbol.facts.clone());
                contract.target_resource_facts.clone_from(&symbol.target_facts);
                contract.target_compat.clone_from(&symbol.targets);
            }
            contract
        })
        .collect()
}

/// Extract every outgoing symbol reference from a SAL symbol.
///
/// A call through a local function value (an `Fn` / `FnOnce` parameter or closure parameter, or
/// a `let` annotated `Fn` or bound to a closure literal) is never an edge while that local is in
/// scope. Any other local (`x: Int`, `for i`, `case Some(v)`) leaves `x(...)` naming the
/// top-level `x`, the rule the scoped walker in `sal-sace` applies.
// @sace-calls bind_fn_local
// @sace-calls collect_block
pub fn extract_refs(item: &Item) -> BTreeSet<SymbolRef> {
    let mut refs = Refs::default();
    item.visit_signature_types(|ty| collect_type_refs(ty, &mut refs.out));
    match item {
        Item::Fn(f) => {
            for p in &f.sig.params {
                if let Some(default) = &p.default {
                    collect_expr_refs(default, &mut refs);
                }
                bind_fn_local(&mut refs, &p.name, Some(&p.ty), None);
            }
            for c in &f.contracts {
                match c {
                    ContractClause::Requires(e, _)
                    | ContractClause::Ensures(e, _)
                    | ContractClause::Decreases(e, _) => {
                        collect_expr_refs(e, &mut refs);
                    }
                }
            }
            collect_scoped(&mut refs, &[], |r| collect_block(&f.body, r));
            for ov in &f.target_overrides {
                collect_scoped(&mut refs, &[], |r| collect_block(&ov.body, r));
            }
        }
        Item::Test(t) => collect_block(&t.body, &mut refs),
        Item::Law(l) => collect_block(&l.as_check_fn().body, &mut refs),
        Item::TypeAlias(t) => {
            if let Some(pred) = &t.predicate {
                collect_expr_refs(pred, &mut refs);
            }
        }
        Item::Record(r) => {
            for (inv, _) in &r.invariants {
                collect_expr_refs(inv, &mut refs);
            }
        }
        Item::Global(g) => collect_expr_refs(&g.value, &mut refs),
        Item::Const(c) => collect_expr_refs(&c.value, &mut refs),
        Item::Flags(f) => {
            for m in &f.members {
                collect_expr_refs(&m.value, &mut refs);
            }
        }
        Item::ExternFn(sig) => {
            for p in &sig.params {
                if let Some(default) = &p.default {
                    collect_expr_refs(default, &mut refs);
                }
            }
        }
        Item::Unit(_) | Item::Choice(_) | Item::Use(_) => {}
    }
    let mut out = refs.out;
    out.retain(|r| r.name != item.name());
    out
}

/// References found so far, and the local function values in scope (see [`extract_refs`]).
#[derive(Default)]
struct Refs {
    out: BTreeSet<SymbolRef>,
    fn_locals: BTreeSet<String>,
}

/// Binds `name` in the current scope: a function value when typed `Fn` / `FnOnce`, or untyped
/// and initialised with a closure literal; any other binding unshadows the name.
fn bind_fn_local(refs: &mut Refs, name: &str, ty: Option<&TypeExpr>, value: Option<&Expr>) {
    let callable = match ty {
        Some(ty) => matches!(ty, TypeExpr::Fn { .. }),
        None => matches!(value, Some(Expr::Closure { .. } | Expr::GenericValue { .. })),
    };
    if callable {
        refs.fn_locals.insert(name.to_string());
    } else {
        refs.fn_locals.remove(name);
    }
}

/// Scans a nested scope in which `shadowed` names are plain values; its bindings end with it.
fn collect_scoped(refs: &mut Refs, shadowed: &[String], scan: impl FnOnce(&mut Refs)) {
    let outer = refs.fn_locals.clone();
    for name in shadowed {
        refs.fn_locals.remove(name);
    }
    scan(refs);
    refs.fn_locals = outer;
}

// @sace-calls collect_scoped
// @sace-calls collect_stmt_refs
fn collect_block(stmts: &[Stmt], refs: &mut Refs) {
    collect_scoped(refs, &[], |refs| stmts.iter().for_each(|s| collect_stmt_refs(s, refs)));
}

// @sace-calls is_builtin_type_name
fn collect_type_refs(ty: &TypeExpr, out: &mut BTreeSet<SymbolRef>) {
    match ty {
        // Lowercase opaque type parameters are bound by the declaration, never symbols.
        TypeExpr::Named(_) if ty.is_type_param() => {}
        TypeExpr::Named(n) => {
            if !is_builtin_type_name(n) {
                out.insert(SymbolRef {
                    name: n.clone(),
                    kind: SymbolRefKind::TypeRef,
                });
            }
        }
        TypeExpr::Fn { params, ret, contracts, .. } => {
            params.iter().for_each(|p| collect_type_refs(&p.ty, out));
            collect_type_refs(ret, out);
            if !contracts.is_empty() {
                let mut fn_refs = Refs::default();
                for p in params {
                    if let Some(name) = &p.name {
                        bind_fn_local(&mut fn_refs, name, Some(&p.ty), None);
                    }
                }
                for clause in &contracts.0 {
                    let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) | ContractClause::Decreases(e, _)) = clause;
                    collect_expr_refs(e, &mut fn_refs);
                }
                out.extend(fn_refs.out);
            }
        }
        TypeExpr::Generic { name, args } => {
            if !is_builtin_type_name(name) {
                out.insert(SymbolRef {
                    name: name.clone(),
                    kind: SymbolRefKind::TypeRef,
                });
            }
            for a in args {
                collect_type_refs(a, out);
            }
        }
        TypeExpr::Array { elem, .. } => collect_type_refs(elem, out),
        TypeExpr::IntLit(_) => {}
        TypeExpr::Binary { lhs, rhs, .. } => {
            collect_type_refs(lhs, out);
            collect_type_refs(rhs, out);
        }
        TypeExpr::Group(inner) => collect_type_refs(inner, out),
    }
}

// @sace-calls bind_fn_local
// @sace-calls collect_block
// @sace-calls collect_scoped
// @sace-calls collect_arm_refs
fn collect_stmt_refs(stmt: &Stmt, refs: &mut Refs) {
    match stmt {
        Stmt::Let { name, ty, value, .. } => {
            if let Some(t) = ty { collect_type_refs(t, &mut refs.out); }
            collect_expr_refs(value, refs);
            bind_fn_local(refs, name, ty.as_ref(), Some(value));
        }
        Stmt::ForRange { var, start, end, body, .. } => {
            collect_expr_refs(start, refs);
            collect_expr_refs(end, refs);
            collect_scoped(refs, std::slice::from_ref(var), |refs| collect_block(body, refs));
        }
        Stmt::ForEach { var, iter, body, .. } => {
            collect_expr_refs(iter, refs);
            collect_scoped(refs, std::slice::from_ref(var), |refs| collect_block(body, refs));
        }
        Stmt::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
            collect_expr_refs(scrutinee, refs);
            pattern.visit_variants(&mut |n| variant_ref(n, true, &mut refs.out));
            collect_scoped(refs, &pattern.bound_names(), |r| collect_block(then_body, r));
            collect_block(else_body, refs);
        }
        Stmt::Match { scrutinee, arms, .. } => {
            collect_expr_refs(scrutinee, refs);
            arms.iter().for_each(|arm| collect_arm_refs(arm, refs));
        }
        Stmt::Fiber(fiber) => {
            for arm in &fiber.arms {
                arm.args.iter().for_each(|arg| collect_expr_refs(&arg.expr, refs));
                collect_scoped(refs, arm.binding.as_slice(), |refs| collect_block(&arm.body, refs));
            }
        }
        _ => stmt.visit_children(|child| match child {
            AstChild::Expr(e) => collect_expr_refs(e, refs),
            AstChild::Block(b) => collect_block(b, refs),
        }),
    }
}

/// A choice-variant reference (`ns::Red`, `Red`, `case Green(s)`), so tools that index
/// variants pull the owning choice in. Locals are lowercase by convention and `None`,
/// `Some`, `Ok`, `Err` and `Unit` are built in; a pattern always names a variant.
fn variant_ref(name: &str, in_pattern: bool, out: &mut BTreeSet<SymbolRef>) {
    let capitalised = name.chars().next().is_some_and(|c| c.is_ascii_uppercase());
    let builtin = matches!(name, "None" | "Some" | "Ok" | "Err" | "Unit");
    if !builtin && (in_pattern || capitalised || name.contains("::")) {
        out.insert(SymbolRef {
            name: name.to_string(),
            kind: SymbolRefKind::TypeRef,
        });
    }
}

// @sace-calls variant_ref
// @sace-calls collect_scoped
/// Payload bindings are plain values within their arm (including guard).
fn collect_arm_refs(arm: &MatchArm, refs: &mut Refs) {
    arm.pattern.visit_variants(&mut |name| variant_ref(name, true, &mut refs.out));
    let bindings = arm.pattern.bound_names();
    collect_scoped(refs, &bindings, |refs| {
        if let Some(guard) = &arm.guard {
            collect_expr_refs(guard, refs);
        }
        collect_block(&arm.body, refs);
    });
}

// @sace-calls bind_fn_local
// @sace-calls collect_block
// @sace-calls collect_scoped
// @sace-calls collect_arm_refs
// @sace-calls variant_ref
fn collect_expr_refs(expr: &Expr, refs: &mut Refs) {
    match expr {
        // Calls and types inside a closure are dependencies of the enclosing symbol.
        Expr::Closure { params, ret_type, body, .. } => {
            params.iter().for_each(|p| {
                collect_type_refs(&p.ty, &mut refs.out);
                if let Some(default) = &p.default { collect_expr_refs(default, refs); }
            });
            collect_type_refs(ret_type, &mut refs.out);
            collect_scoped(refs, &[], |refs| {
                params.iter().for_each(|p| bind_fn_local(refs, &p.name, Some(&p.ty), None));
                collect_block(body, refs);
            });
            return;
        }
        Expr::Var(name, _) => { variant_ref(name, false, &mut refs.out); return; }
        Expr::GenericValue { name, type_args, .. } => {
            type_args.iter().for_each(|ty| collect_type_refs(ty, &mut refs.out));
            if !refs.fn_locals.contains(name) {
                refs.out.insert(SymbolRef { name: name.clone(), kind: SymbolRefKind::Calls });
            }
            return;
        }
        Expr::UnitWrap { unit, .. } => { refs.out.insert(SymbolRef { name: unit.clone(), kind: SymbolRefKind::TypeRef }); }
        Expr::Cast { ty, .. } => collect_type_refs(ty, &mut refs.out),
        Expr::Call { callee, type_args, .. } => {
            type_args.iter().for_each(|ty| collect_type_refs(ty, &mut refs.out));
            // `ns::Record(...)` constructs a type; classify by the last path segment.
            let kind = if callee
                .rsplit("::")
                .next()
                .and_then(|name| name.chars().next())
                .is_some_and(|c| c.is_ascii_uppercase())
            {
                SymbolRefKind::TypeRef
            } else {
                SymbolRefKind::Calls
            };
            // A call through a local function value in scope is never an edge.
            if !refs.fn_locals.contains(callee) {
                refs.out.insert(SymbolRef { name: callee.clone(), kind });
            }
        }
        Expr::MethodCall { method, .. } => {
            refs.out.insert(SymbolRef { name: method.clone(), kind: SymbolRefKind::Calls });
        }
        Expr::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
            collect_expr_refs(scrutinee, refs);
            pattern.visit_variants(&mut |n| variant_ref(n, true, &mut refs.out));
            collect_scoped(refs, &pattern.bound_names(), |r| collect_block(then_body, r));
            collect_block(else_body, refs);
            return;
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_expr_refs(scrutinee, refs);
            arms.iter().for_each(|arm| collect_arm_refs(arm, refs));
            return;
        }
        _ => {}
    }
    expr.visit_children(|child| match child {
        AstChild::Expr(e) => collect_expr_refs(e, refs),
        AstChild::Block(b) => collect_block(b, refs),
    });
}
