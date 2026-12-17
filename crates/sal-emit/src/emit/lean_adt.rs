//! `FIR` 3.3 recursive algebraic data types for `sal emit lean`.
//!
//! A user choice whose variants reach itself (directly, or through the other choices of one
//! strongly connected group) extracts as a Lean 4 `inductive`, a `mutual` block for a group.
//! Inside the declaration the group's own members are named relative: they are the
//! declaration's locals, and their `_root_` names do not exist yet. Only a direct field may
//! recurse, because Lean cannot derive `DecidableEq` for a nested inductive (`Option T`,
//! `List T`, arrays, tuples). The `Inhabited` instance of each member takes, in tag order, the
//! first variant whose fields already have a zero value. That is SAL's zero value exactly when
//! it is the tag-0 variant, and [`lean_zero`] refuses any other `Default`.
//!
//! A function that calls itself is a Lean `def` with `termination_by structural p`. Every
//! self-call must pass, at parameter `p`, a variable that a variant pattern binds by matching
//! `p` or such a variable, at any depth, and whose type is `p`'s own self-recursive choice. Any
//! other recursion fails closed. Its obligations are proved by `induction p`. Recursive
//! functions unfold by their per-constructor equation lemmas, never by `eq_def`, which would
//! loop. The induction hypotheses discharge every recursive call.

#![forbid(unsafe_code)]

use super::lean_expr::{lean_callees, lean_children, lean_is_eq_helper};
use super::lean_names::{LeanFir, LeanVars, lean_bind_param, lean_bind_self, lean_decl_name, lean_ref};
use super::lean_types::{ChoiceKind, choice_kind, lean_choice_inductive, lean_choice_inhabited, lean_choice_origin, lean_default, lean_type_deps};
use super::{EmitError, lean_unsupported};
use sal_mir::fir::{FirExpr, FirFn, FirModule, FirPattern, FirType, FirVar};
use sal_mir::mir::MirChoiceOrigin;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// The declared types the fields of record or choice `name` reference (see `lean_type_deps`).
// @sace-calls lean_type_deps
fn lean_type_edges(fir: &FirModule, name: &str) -> Result<Vec<String>, EmitError> {
    let mut deps = Vec::new();
    let fields: Vec<&FirType> = match (fir.records.get(name), fir.choices.get(name)) {
        (Some(r), _) => r.fields.iter().map(|(_, t)| t).collect(),
        (None, Some(c)) => c.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t)).collect(),
        (None, None) => Vec::new(),
    };
    for t in fields {
        lean_type_deps(fir, t, &mut deps)?;
    }
    Ok(deps)
}

/// Tarjan's strongly connected components of the declared-type graph.
struct LeanSccs<'a> {
    fir: &'a FirModule,
    index: BTreeMap<String, usize>,
    stack: Vec<String>,
    out: Vec<Vec<String>>,
}

impl LeanSccs<'_> {
    /// Visits `name`, returning its low link.
    // @sace-calls lean_type_edges
    fn lean_scc_visit(&mut self, name: &str) -> Result<usize, EmitError> {
        let i = self.index.len();
        self.index.insert(name.to_string(), i);
        self.stack.push(name.to_string());
        let mut low = i;
        for d in lean_type_edges(self.fir, name)? {
            let l = match self.index.get(&d) {
                None => self.lean_scc_visit(&d)?,
                Some(&j) if self.stack.contains(&d) => j,
                Some(_) => continue,
            };
            low = low.min(l);
        }
        if low == i {
            let at = self.stack.iter().rposition(|n| n == name).unwrap_or(0);
            self.out.push(self.stack.split_off(at));
        }
        Ok(low)
    }
}

/// Every record and user choice of `fir` as strongly connected groups, dependencies first.
/// Roots and fields are visited in declaration order, so a module without recursive types
/// keeps its exact depth-first declaration order.
// @sace-calls lean_choice_origin
// @sace-calls lean_scc_visit
pub(super) fn lean_type_sccs(fir: &FirModule) -> Result<Vec<Vec<String>>, EmitError> {
    let mut t = LeanSccs { fir, index: BTreeMap::new(), stack: Vec::new(), out: Vec::new() };
    let user = fir.choices.values().filter(|c| lean_choice_origin(c) == MirChoiceOrigin::User).map(|c| &c.name);
    for name in fir.records.keys().chain(user) {
        if !t.index.contains_key(name) {
            t.lean_scc_visit(name)?;
        }
    }
    Ok(t.out)
}

/// `true` when group `scc` is recursive: several members, or one that references itself.
// @sace-calls lean_type_edges
pub(super) fn lean_scc_recursive(fir: &FirModule, scc: &[String]) -> Result<bool, EmitError> {
    match scc {
        [one] => Ok(lean_type_edges(fir, one)?.contains(one)),
        _ => Ok(scc.len() > 1),
    }
}

/// The recursive group containing type `name`, if any.
// @sace-calls lean_type_sccs
// @sace-calls lean_scc_recursive
fn lean_rec_group(fir: &FirModule, name: &str) -> Result<Option<Vec<String>>, EmitError> {
    for scc in lean_type_sccs(fir)? {
        if scc.iter().any(|n| n == name) {
            return Ok(lean_scc_recursive(fir, &scc)?.then_some(scc));
        }
    }
    Ok(None)
}

/// `true` when the `Inhabited` zero value of `ty` is SAL's zero value (tag 0 with zero
/// payloads all the way down); only a recursive choice whose tag-0 variant recurses breaks it.
// @sace-calls choice_kind
// @sace-calls lean_rec_group
// @sace-calls lean_witnesses
pub(super) fn lean_zero_exact(fir: &FirModule, ty: &FirType) -> Result<bool, EmitError> {
    let all = |ts: Vec<&FirType>| -> Result<bool, EmitError> {
        for t in ts {
            if !lean_zero_exact(fir, t)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    match ty {
        FirType::Record(n) => all(fir.records.get(n).map(|r| r.fields.iter().map(|(_, t)| t).collect()).unwrap_or_default()),
        FirType::Choice(n) => match choice_kind(fir, n)? {
            ChoiceKind::Option(_) => Ok(true),
            ChoiceKind::Result(t, _) => lean_zero_exact(fir, t),
            ChoiceKind::User(c) => match lean_rec_group(fir, n)? {
                Some(scc) => Ok(lean_witnesses(fir, &scc)?.iter().any(|(m, _, exact)| m == n && *exact)),
                None => all(c.variants.iter().min_by_key(|v| v.tag).map(|v| v.fields.iter().map(|(_, t)| t).collect()).unwrap_or_default()),
            },
        },
        FirType::Array(t, _) => lean_zero_exact(fir, t),
        FirType::Tuple(ts) => all(ts.iter().collect()),
        _ => Ok(true),
    }
}

/// The `Inhabited` witnesses of recursive group `scc`, in instance order: per member, the tag
/// of the first variant whose fields all have a zero value once the earlier instances exist,
/// and whether that is SAL's zero value.
// @sace-calls lean_zero_exact
// @sace-calls lean_unsupported
fn lean_witnesses(fir: &FirModule, scc: &[String]) -> Result<Vec<(String, i64, bool)>, EmitError> {
    let (mut done, mut order) = (BTreeMap::<String, bool>::new(), Vec::new());
    while done.len() < scc.len() {
        let before = done.len();
        let pending: Vec<String> = scc.iter().filter(|n| !done.contains_key(*n)).cloned().collect();
        for n in &pending {
            let c = fir.choices.get(n).ok_or_else(|| lean_unsupported(format!("record `{n}` in a recursive type cycle")))?;
            let mut variants: Vec<_> = c.variants.iter().collect();
            variants.sort_by_key(|v| v.tag);
            'variants: for (i, v) in variants.iter().enumerate() {
                let mut exact = i == 0;
                for (_, t) in &v.fields {
                    match t {
                        FirType::Choice(m) if scc.contains(m) => match done.get(m) {
                            Some(e) => exact &= *e,
                            None => continue 'variants,
                        },
                        _ => exact &= lean_zero_exact(fir, t)?,
                    }
                }
                done.insert(n.clone(), exact);
                order.push((n.clone(), v.tag, exact));
                break;
            }
        }
        if done.len() == before {
            let n = pending.first().map_or("", String::as_str);
            return Err(lean_unsupported(format!("recursive choice `{n}` without a non-recursive variant")));
        }
    }
    Ok(order)
}

/// SAL's zero value of `ty` (`FIR` `Default`), refused for a recursive choice whose tag-0
/// variant recurses: its `Inhabited` instance is another variant.
// @sace-calls lean_zero_exact
// @sace-calls lean_default
// @sace-calls lean_unsupported
pub(super) fn lean_zero(fir: &LeanFir<'_>, ty: &FirType) -> Result<String, EmitError> {
    if !lean_zero_exact(fir, ty)? {
        return Err(lean_unsupported(format!("the zero value of `{ty:?}` (a recursive choice whose tag-0 variant recurses)")));
    }
    lean_default(fir, ty)
}

/// Recursive group `scc` as one `inductive` (a `mutual` block for several), then the
/// `Inhabited` instance of each member in witness order.
// @sace-calls lean_choice_inductive
// @sace-calls lean_choice_inhabited
// @sace-calls lean_witnesses
// @sace-calls lean_type_deps
// @sace-calls lean_ref
// @sace-calls lean_unsupported
pub(super) fn lean_rec_type_decls(fir: &LeanFir<'_>, scc: &[String], out: &mut String) -> Result<(), EmitError> {
    let mut choices = Vec::new();
    for n in scc {
        let c = fir.choices.get(n).ok_or_else(|| lean_unsupported(format!("record `{n}` in a recursive type cycle")))?;
        for (_, t) in c.variants.iter().flat_map(|v| &v.fields) {
            let mut deps = Vec::new();
            lean_type_deps(fir, t, &mut deps)?;
            let direct = matches!(t, FirType::Choice(m) if scc.contains(m));
            if !direct && deps.iter().any(|d| scc.contains(d)) {
                return Err(lean_unsupported(format!("recursive choice `{n}` nested in a container (only a direct field may recurse)")));
            }
        }
        choices.push(c);
    }
    if let [c] = choices.as_slice() {
        lean_choice_inductive(fir, c, scc, out)?;
        out.push_str("  deriving Repr, DecidableEq, BEq\n\n");
    } else {
        out.push_str("mutual\n");
        for c in &choices {
            lean_choice_inductive(fir, c, scc, out)?;
        }
        let names: Vec<String> = scc.iter().map(|n| lean_ref(fir, n)).collect();
        let _ = writeln!(out, "end\nderiving instance Repr, DecidableEq, BEq for {}\n", names.join(", "));
    }
    for (n, tag, _) in lean_witnesses(fir, scc)? {
        let v = fir.choices.get(&n).and_then(|c| c.variants.iter().find(|v| v.tag == tag).map(|v| (c, v)));
        let (c, v) = v.ok_or_else(|| lean_unsupported(format!("choice `{n}` without variants")))?;
        lean_choice_inhabited(fir, c, v, out)?;
    }
    Ok(())
}

/// The variables that are structural subterms of parameter `param` of `f` (of its type
/// `choice`): `pats` are bound by a variant pattern of a match on `param` or on another member
/// of `pats` (Lean refines only such a discriminant), `args` adds their `let` aliases (Lean
/// unfolds those in a recursive call's argument).
// @sace-calls lean_children
fn lean_subterms(e: &FirExpr, param: FirVar, choice: &str, pats: &mut BTreeSet<FirVar>, args: &mut BTreeSet<FirVar>) {
    match e {
        FirExpr::Match { scrutinee, arms } if matches!(**scrutinee, FirExpr::Var(s) if s == param || pats.contains(&s)) => {
            for arm in arms {
                if let FirPattern::Variant { binds, .. } = &arm.pattern {
                    let own = binds.iter().filter(|(_, b)| matches!(&b.ty, FirType::Choice(c) if c == choice));
                    for (_, b) in own {
                        pats.insert(b.var);
                        args.insert(b.var);
                    }
                }
            }
        }
        FirExpr::Let { binds, value, .. } => {
            if let ([b], FirExpr::Var(v)) = (binds.as_slice(), &**value)
                && args.contains(v)
            {
                args.insert(b.var);
            }
        }
        _ => {}
    }
    for c in lean_children(e) {
        lean_subterms(c, param, choice, pats, args);
    }
}

/// The argument lists of every call `e` makes to function `name`.
// @sace-calls lean_children
fn lean_self_calls<'e>(name: &str, e: &'e FirExpr, out: &mut Vec<&'e [FirExpr]>) {
    if let FirExpr::Call { callee, args } = e
        && callee == name
    {
        out.push(args);
    }
    for c in lean_children(e) {
        lean_self_calls(name, c, out);
    }
}

/// The parameter a self-recursive `f` decreases on structurally: a non-`edit` parameter of a
/// self-recursive choice type at which every self-call of the body passes one of its
/// structural subterms. `None` when `f` does not call itself, or recurses any other way.
// @sace-calls lean_rec_group
// @sace-calls lean_self_calls
// @sace-calls lean_subterms
pub(super) fn lean_rec_param(fir: &FirModule, f: &FirFn) -> Option<usize> {
    let mut calls = Vec::new();
    lean_self_calls(&f.name, &f.body, &mut calls);
    if calls.is_empty() {
        return None;
    }
    f.params.iter().enumerate().find_map(|(i, p)| {
        let FirType::Choice(choice) = &p.bind.ty else { return None };
        let own = lean_rec_group(fir, choice).ok().flatten().is_some_and(|g| g.len() == 1);
        let (mut pats, mut args) = (BTreeSet::new(), BTreeSet::new());
        lean_subterms(&f.body, p.bind.var, choice, &mut pats, &mut args);
        let decreases = calls.iter().all(|a| matches!(a.get(i), Some(FirExpr::Var(x)) if args.contains(x)));
        (!p.edit && own && decreases).then_some(i)
    })
}

/// `true` when `name` is a structurally recursive function of `fir`.
// @sace-calls lean_rec_param
pub(super) fn lean_is_rec(fir: &FirModule, name: &str) -> bool {
    fir.function(name).is_some_and(|f| lean_rec_param(fir, f).is_some())
}

/// The function being defined (`raw`, recursive at the parameter named `param`) bound as its
/// own local in `vars`, and the `termination_by` clause that ends its definition.
// @sace-calls lean_bind_self
// @sace-calls lean_decl_name
// @sace-calls lean_unsupported
pub(super) fn lean_rec_tail(vars: &mut LeanVars, raw: &str, params: &[String], param: &str) -> Result<String, EmitError> {
    let local = lean_decl_name(raw);
    let head = local.split('.').next().unwrap_or_default();
    if params.iter().any(|p| p == head) {
        return Err(lean_unsupported(format!("recursive function `{raw}` with a parameter named `{head}`")));
    }
    lean_bind_self(vars, raw);
    Ok(format!("\ntermination_by structural {param}"))
}

/// Functions in definition order (callees first). A function may call itself only by
/// structural recursion ([`lean_rec_param`]); any other recursion fails closed.
// @sace-calls lean_def_visit
// @sace-calls lean_is_eq_helper
pub(super) fn lean_def_order(fir: &FirModule) -> Result<Vec<&FirFn>, EmitError> {
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for f in fir.functions.iter().filter(|f| !lean_is_eq_helper(&f.name)) {
        lean_def_visit(fir, f, &mut active, &mut done, &mut order)?;
    }
    Ok(order)
}

/// Depth-first post-order step of [`lean_def_order`].
// @sace-calls lean_callees
// @sace-calls lean_rec_param
// @sace-calls lean_unsupported
fn lean_def_visit<'a>(
    fir: &'a FirModule,
    f: &'a FirFn,
    active: &mut BTreeSet<String>,
    done: &mut BTreeSet<String>,
    order: &mut Vec<&'a FirFn>,
) -> Result<(), EmitError> {
    if done.contains(&f.name) {
        return Ok(());
    }
    let (mut deps, mut req) = (BTreeSet::new(), BTreeSet::new());
    lean_callees(&f.body, &mut deps);
    f.requires.iter().for_each(|c| lean_callees(&c.body, &mut req));
    // The `requires` precede `def f`, and only structural recursion has a termination proof
    // (no `partial`): fail closed instead of emitting `Unknown identifier` or `sorry`.
    let bad_self = deps.contains(&f.name) && lean_rec_param(fir, f).is_none();
    if !active.insert(f.name.clone()) || req.contains(&f.name) || bad_self {
        return Err(lean_unsupported(format!("recursive function `{}` (only structural recursion on a recursive choice extracts)", f.name)));
    }
    deps.extend(req);
    f.ensures.iter().for_each(|c| lean_callees(&c.body, &mut deps));
    for d in deps.iter().filter(|d| **d != f.name) {
        let g = fir.function(d).ok_or_else(|| lean_unsupported(format!("call to unknown function `{d}`")))?;
        lean_def_visit(fir, g, active, done, order)?;
    }
    active.remove(&f.name);
    done.insert(f.name.clone());
    order.push(f);
    Ok(())
}

/// For a structurally recursive `f`: the name of its decreasing parameter in the obligation's
/// binders, and the recursive functions reachable from `roots` (unfolded by their equation
/// lemmas in an induction proof).
// @sace-calls lean_bind_param
// @sace-calls lean_fn_closure
// @sace-calls lean_is_rec
// @sace-calls lean_rec_param
// @sace-calls lean_ref
pub(super) fn lean_induction(fir: &LeanFir<'_>, f: &FirFn, roots: &BTreeSet<String>) -> Option<(String, Vec<String>)> {
    let i = lean_rec_param(fir, f)?;
    let mut vars = LeanVars::default();
    let names: Vec<String> = f.params.iter().map(|p| lean_bind_param(&mut vars, &p.bind)).collect();
    let closure = super::lean_thm::lean_fn_closure(fir, roots.clone());
    let eqns = closure.iter().filter(|g| lean_is_rec(fir, g)).map(|g| lean_ref(fir, g)).collect();
    Some((names.get(i)?.clone(), eqns))
}

/// Partial-correctness rules: sequencing and branching under `SalRt.holds`.
const REC_HOLDS_RULES: &str = "have «$hbind» {α β : Type} (x : Except SalRt.SalFault α) (f : α → Except SalRt.SalFault β) (p : β → Except SalRt.SalFault Bool) (h : ∀ a, x = .ok a → SalRt.holds (f a) p) : SalRt.holds (SalRt.bind x f) p := (by cases hx : x <;> simp only [SalRt.bind_ok, SalRt.bind_error, SalRt.holds_error] <;> first | trivial | exact h _ hx); \
have «$hite» {α : Type} {c : Prop} [d : Decidable c] (a b : Except SalRt.SalFault α) (p : α → Except SalRt.SalFault Bool) (h1 : c → SalRt.holds a p) (h2 : ¬c → SalRt.holds b p) : SalRt.holds (if c then a else b) p := (by cases d with | isTrue h => simpa [h] using h1 h | isFalse h => simpa [h] using h2 h)";

/// Fault-freedom rules: sequencing, values, branching, and a call some hypothesis (the
/// induction hypothesis of a recursive call) proves fault-free, under `SalRt.exitWP`.
const REC_SAFE_RULES: &str = "have «$ebind» {α β : Type} (x : Except SalRt.SalFault α) (f : α → Except SalRt.SalFault β) (k : β → Prop) (h : SalRt.exitWP x (fun a => SalRt.exitWP (f a) k)) : SalRt.exitWP (SalRt.bind x f) k := (by rw [SalRt.exitWP_bind]; exact h); \
have «$eok» {α : Type} (a : α) (k : α → Prop) (h : k a) : SalRt.exitWP (.ok a) k := (by rw [SalRt.exitWP_ok]; exact h); \
have «$eite» {α : Type} {c : Prop} [d : Decidable c] (a b : Except SalRt.SalFault α) (k : α → Prop) (h1 : c → SalRt.exitWP a k) (h2 : ¬c → SalRt.exitWP b k) : SalRt.exitWP (if c then a else b) k := (by cases d with | isTrue h => simpa [h] using h1 h | isFalse h => simpa [h] using h2 h); \
have «$erec» {α : Type} (x : Except SalRt.SalFault α) (k : α → Prop) (hs : ∀ e, x ≠ .error e) (hn : ∀ a, x = .ok a → k a) : SalRt.exitWP x k := (by cases hx : x with | error e => exact absurd hx (hs e) | ok a => exact hn a hx)";

/// Turns `∀ «$e», x ≠ .error «$e»` into `SalRt.exitWP x (fun _ => True)`.
const REC_SAFE: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (e : SalRt.SalFault), SalRt.exitWP x (fun _ => True) → x ≠ .error e from by intro α x e; cases x <;> simp)";

/// Writes theorem `sig : stmt` with its structural-induction proof when `stmt` is an
/// obligation (`∀ «$e», f .. ≠ .error «$e»` or `SalRt.holds (f ..) ..`) of a recursive function
/// decreasing on `var`, unfolding `unfold` by `eq_def` and the recursive `eqns` by their
/// equation lemmas. `false` (nothing written) for other shapes.
// @sace-calls lean_induction_proof
pub(super) fn lean_induction_theorem(var: &str, eqns: &[String], unfold: &[String], stmt: &str, sig: &str, out: &mut String) -> bool {
    let Some(proof) = lean_induction_proof(var, eqns, unfold, stmt) else { return false };
    let _ = writeln!(out, "{sig} :\n    {stmt} := by\n  {proof}\n");
    true
}

/// The proof behind [`lean_induction_theorem`], or `None` for other statement shapes.
fn lean_induction_proof(var: &str, eqns: &[String], unfold: &[String], stmt: &str) -> Option<String> {
    let norm = ["SalRt.bind_ret", "SalRt.bind_assoc", "SalRt.bind_ok", "SalRt.bind_error"].map(String::from);
    let defs: Vec<String> = unfold.iter().map(|n| format!("{n}.eq_def")).chain(eqns.iter().cloned()).chain(norm).collect();
    let step = format!("(try simp only [{}] at *)", defs.join(", "));
    let lemmas = ["SalRt.holds_ok", "SalRt.holds_error", "SalRt.exitWP_ok", "SalRt.exitWP_error", "SalRt.bind_ok", "SalRt.bind_error", "SalRt.bind_ret",
        "SalRt.bind_assoc", "Except.ok.injEq", "reduceCtorEq", "decide_eq_true_eq", "ite_true", "ite_false", "↓reduceIte"];
    let lemmas: Vec<&str> = eqns.iter().map(String::as_str).chain(lemmas).collect();
    let close = format!("(try simp_all only [{}]) <;> (try simp only [SalRt.bind] at *) <;> sal_ok", lemmas.join(", "));
    if stmt.starts_with("∀ «$e», ") {
        return Some(format!(
            "{REC_SAFE_RULES}; induction {var} <;> intro «$e» <;> {step} <;> {REC_SAFE} <;> (repeat' (first | (with_reducible apply «$ebind») | (with_reducible apply «$eok») | (with_reducible apply «$eite») | (apply «$erec»; assumption) | (with_reducible intro) | (exact True.intro) | split)) <;> (try clear «$ebind» «$eok» «$eite» «$erec») <;> {close}"
        ));
    }
    stmt.starts_with("SalRt.holds ").then(|| format!(
        "{REC_HOLDS_RULES}; induction {var} <;> {step} <;> (repeat' (first | (with_reducible apply «$hbind») | (with_reducible apply «$hite») | (with_reducible intro) | (simp only [SalRt.holds_ok, SalRt.holds_error]) | split)) <;> (try clear «$hbind» «$hite») <;> {close}"
    ))
}
