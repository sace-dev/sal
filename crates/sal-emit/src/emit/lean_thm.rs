//! Proof obligations of `sal emit lean`, as kernel-checked theorems:
//!
//! * `f.noFault` — `f` never faults (under its `requires`), for every `f` that can fault;
//! * `f.ensures_<i>_holds` — every result `f` returns satisfies `ensures` clause `i`;
//! * a `law` `L` — every `ensures` clause holds (under the law's `requires`).
//!
//! Every theorem is declared under `«$SalProof»` (see [`lean_proof_name`]), a namespace no SAL
//! name can reach, and refers to the module's declarations by absolute name.
//!
//! Each proof case-splits choices, unfolds reached defs, and closes with `sal_ok` (never `sorry`).

#![forbid(unsafe_code)]

#[path = "lean_goal.rs"]
pub(super) mod lean_goal;

use super::lean_expr::{lean_callees, lean_children, lean_has_checks, lean_is_eq_helper};
use super::lean_names::{LeanFir, LeanVars, lean_bind_param, lean_proof_name, lean_ref};
use super::lean_types::{ChoiceKind, choice_kind, lean_type};
use super::{EmitError, LeanEmitted, LeanTheoremTarget, lean_unsupported};
use sal_core::ast::LawProof;
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirBind, FirExpr, FirFn, FirLaw, FirModule, FirType};
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[path = "lean_call.rs"]
mod lean_call;

/// One obligation before rendering.
struct LeanObligation {
    name: String, binders: String, hyps: Vec<String>, stmt: String, intro: &'static str,
    cases: Vec<(String, String)>, unfold: Vec<String>, calls: Vec<lean_call::Rule>,
    range_index: Option<String>, loop_index: Option<String>, induct: Option<(String, Vec<String>)>,
    quantified: bool, partial_loop: bool, opaque_override: bool, target: Option<LeanTheoremTarget>,
}

/// The `rcases` pattern splitting a value of `ty` (`None`: no split), `depth` levels deep.
// @sace-calls choice_kind
fn lean_rcases_pattern(fir: &FirModule, ty: &FirType, depth: u32) -> Result<Option<String>, EmitError> {
    let FirType::Choice(n) = ty else { return Ok(None) };
    if depth == 0 {
        return Ok(None);
    }
    let sub = |t: &FirType| -> Result<String, EmitError> {
        Ok(lean_rcases_pattern(fir, t, depth - 1)?.unwrap_or_else(|| "_".to_string()))
    };
    Ok(Some(match choice_kind(fir, n)? {
        ChoiceKind::Option(t) => format!("(_ | ⟨{}⟩)", sub(t)?),
        ChoiceKind::Result(t, e) => format!("(⟨{}⟩ | ⟨{}⟩)", sub(t)?, sub(e)?),
        ChoiceKind::User(c) => {
            let mut variants: Vec<_> = c.variants.iter().collect();
            variants.sort_by_key(|v| v.tag);
            let mut alts = Vec::new();
            for v in variants {
                let fields = v.fields.iter().map(|(_, t)| sub(t)).collect::<Result<Vec<_>, _>>()?;
                alts.push(format!("⟨{}⟩", fields.join(", ")));
            }
            format!("({})", alts.join(" | "))
        }
    }))
}

/// Every user function reachable from `roots` (bodies and contract clauses).
// @sace-calls lean_callees
// @sace-calls lean_is_eq_helper
pub(super) fn lean_fn_closure(fir: &FirModule, roots: BTreeSet<String>) -> BTreeSet<String> {
    let mut seen = BTreeSet::new();
    let mut work: Vec<String> = roots.into_iter().collect();
    while let Some(name) = work.pop() {
        if lean_is_eq_helper(&name) || !seen.insert(name.clone()) {
            continue;
        }
        if let Some(f) = fir.function(&name) {
            let mut next = BTreeSet::new();
            lean_callees(&f.body, &mut next);
            f.requires.iter().chain(&f.ensures).for_each(|c| lean_callees(&c.body, &mut next));
            work.extend(next);
        }
    }
    seen
}

/// Definitions a proof unfolds (never `eq_def` of any `target(...)`-overridden callee != `owner`),
/// plus whether any overridden callee was kept opaque.
// @sace-calls lean_ref
// @sace-calls lean_callees
// @sace-calls lean_is_eq_helper
// @sace-calls lean_is_rec
fn lean_unfold_set(fir: &LeanFir<'_>, owner: Option<&str>, roots: BTreeSet<String>, extra: &[String]) -> (Vec<String>, bool) {
    let (mut out, mut seen, mut opaque) = (extra.to_vec(), BTreeSet::new(), false);
    let mut work: Vec<String> = roots.into_iter().collect();
    while let Some(name) = work.pop() {
        if lean_is_eq_helper(&name) || !seen.insert(name.clone()) { continue; }
        let lean = lean_ref(fir, &name);
        let skip_body = owner != Some(name.as_str()) && fir.fn_has_target_overrides(&name);
        if let Some(f) = fir.function(&name) {
            out.extend(f.requires.iter().map(|c| format!("{lean}.requires_{}", c.index)));
            let mut next = BTreeSet::new();
            if !skip_body { lean_callees(&f.body, &mut next); }
            f.requires.iter().chain(&f.ensures).for_each(|c| lean_callees(&c.body, &mut next));
            work.extend(next);
        }
        if skip_body { opaque = true; } else if !super::lean_adt::lean_is_rec(fir, &name) { out.push(lean); }
    }
    (out, opaque)
}

/// `(binders, args, case splits)` of a parameter list.
type LeanBinders = (String, String, Vec<(String, String)>);

/// Binders `(p : T) ..`, the argument list, and the case splits of `params`.
// @sace-calls lean_bind_param
// @sace-calls lean_rcases_pattern
// @sace-calls lean_type
fn lean_binders(fir: &LeanFir<'_>, params: &[FirBind]) -> Result<LeanBinders, EmitError> {
    let mut vars = LeanVars::default();
    let (mut binders, mut args, mut cases) = (Vec::new(), Vec::new(), Vec::new());
    for p in params {
        let name = lean_bind_param(&mut vars, p);
        binders.push(format!("({name} : {})", lean_type(fir, &p.ty)?));
        if let Some(pat) = lean_rcases_pattern(fir, &p.ty, 2)? {
            cases.push((name.clone(), pat));
        }
        args.push(name);
    }
    Ok((binders.join(" "), args.join(" "), cases))
}

/// `true` when `f` can fault: it checks something itself or calls a function that can.
// @sace-calls lean_fn_closure
// @sace-calls lean_has_checks
fn lean_may_fault(fir: &FirModule, f: &FirFn) -> bool {
    let mut seen = BTreeSet::new();
    seen.insert(f.name.clone());
    lean_fn_closure(fir, seen).iter().filter_map(|n| fir.function(n)).any(|g| lean_has_checks(&g.body))
}

// @sace-calls bind
fn lean_post_args(f: &FirFn) -> Result<String, EmitError> {
    // Contract ABI: post-state parameters, original edits, non-Unit result.
    // FIR packs (result, edits...) as a right-nested product.
    let mut vars = LeanVars::default();
    let mut post_args = Vec::new();
    let mut old = Vec::new();
    let edits = f.params.iter().filter(|p| p.edit).count();
    let mut tail = String::from("«$r»");
    for p in &f.params {
        let arg = lean_bind_param(&mut vars, &p.bind);
        if p.edit {
            old.push(arg);
            tail.push_str(".2");
            post_args.push(if old.len() == edits { tail.clone() } else { format!("{tail}.1") });
        } else {
            post_args.push(arg);
        }
    }
    post_args.extend(old);
    if f.ret != FirType::Unit {
        post_args.push(if edits == 0 { "«$r»" } else { "«$r».1" }.to_string());
    }
    if f.ensures.iter().any(|c| c.params.len() != post_args.len()) {
        return Err(lean_unsupported("postcondition arity"));
    }
    Ok(post_args.join(" "))
}

fn expr_quantified(e: &FirExpr) -> bool {
    matches!(e, FirExpr::Forall { .. } | FirExpr::Exists { .. }) || lean_children(e).into_iter().any(expr_quantified)
}

// @sace-calls lean_fn_closure
// @sace-calls expr_quantified
fn closure_quantified(fir: &FirModule, roots: &BTreeSet<String>) -> bool {
    lean_fn_closure(fir, roots.clone()).into_iter().filter_map(|n| fir.function(&n)).any(|g| {
        expr_quantified(&g.body) || g.requires.iter().chain(&g.ensures).any(|c| expr_quantified(&c.body))
    })
}

// @sace-calls lean_bind_param
fn loop_index_param(f: &FirFn) -> Option<String> {
    let index = &f.params.first()?.bind;
    (f.name.contains("$sal_loop") && index.ty == FirType::Int(IntWidth::Int64)).then(|| lean_bind_param(&mut LeanVars::default(), index))
}

/// Restrict branch splitting to a direct loop precondition. Splitting an
/// entire iteration with several calls can exhaust the proof budget.
// @sace-calls loop_index_param
fn range_precondition(f: &FirFn) -> Option<String> {
    let index = loop_index_param(f)?;
    let FirExpr::Check { cond, .. } = &f.body else { return None };
    matches!(cond.as_ref(), FirExpr::Requires { .. }).then_some(index)
}

// @sace-calls range_precondition
// @sace-calls closure_quantified
// @sace-calls loop_index_param
// @sace-calls rules
// @sace-calls slice_len_stmts
// @sace-calls lean_post_args
/// The `noFault` and `ensures` obligations of function `f`.
// @sace-calls lean_binders
// @sace-calls lean_callees
// @sace-calls lean_ref
// @sace-calls lean_proof_name
// @sace-calls exiting
// @sace-calls annotated
// @sace-calls lean_may_fault
// @sace-calls lean_unfold_set
// @sace-calls lean_unsupported
// @sace-calls lean_induction
fn lean_fn_obligations(fir: &LeanFir<'_>, f: &FirFn, called: bool, per_clause_loops: bool) -> Result<Vec<LeanObligation>, EmitError> {
    let params: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    let (binders, args, cases) = lean_binders(fir, &params)?;
    let name = lean_ref(fir, &f.name);
    let call = if args.is_empty() { name.clone() } else { format!("{name} {args}") };
    let hyps: Vec<String> = f.requires.iter().map(|c| format!("{name}.requires_{} {args}", c.index)).collect();
    let roots: BTreeSet<String> = [f.name.clone()].into_iter().collect();
    let post_args = lean_post_args(f)?;
    let calls = lean_call::rules(fir, f)?;
    let mut out = Vec::new();
    let base = |target: Option<LeanTheoremTarget>, oname: String, stmt: String, intro: &'static str, roots: BTreeSet<String>, extra: &[String]| {
        let (quantified, induct) = (closure_quantified(fir, &roots), super::lean_adt::lean_induction(fir, f, &roots));
        let (unfold, opaque_override) = lean_unfold_set(fir, Some(f.name.as_str()), roots, extra);
        LeanObligation {
            name: oname, binders: binders.clone(), hyps: hyps.clone(), stmt, intro, cases: cases.clone(),
            unfold, calls: calls.clone(), range_index: range_precondition(f), loop_index: loop_index_param(f),
            quantified, partial_loop: false, opaque_override, induct, target,
        }
    };
    if super::lean_expr::lean_loop::annotated(&f.body) {
        let is_exit = super::lean_expr::lean_loop::exiting(&f.body);
        let (mut deps, mut clauses, mut post) = (roots.clone(), Vec::new(), String::from("True"));
        for c in &f.ensures {
            lean_callees(&c.body, &mut deps);
            let clause = format!("{name}.ensures_{}", c.index);
            post.push_str(&format!(" ∧ {clause} {post_args} = .ok true"));
            clauses.push(clause);
        }
        let wp = if is_exit { "SalRt.exitWP" } else { "«$SalProof».«$vc».wp" };
        out.push(base(Some(LeanTheoremTarget::FnTotal(f.name.clone())), lean_proof_name(&f.name, "«$total»"), format!("{wp} ({call}) (fun «$r» => {post})"), "", deps, &clauses));
        if per_clause_loops && !is_exit && !f.name.starts_with(super::lean_names::LEAN_PROOF_NS) {
            for c in &f.ensures {
                let clause = format!("{name}.ensures_{}", c.index);
                let mut cr = roots.clone();
                lean_callees(&c.body, &mut cr);
                let mut o = base(Some(LeanTheoremTarget::FnEnsures(f.name.clone(), c.index)), lean_proof_name(&f.name, &format!("ensures_{}_holds", c.index)), format!("SalRt.holds ({call}) (fun «$r» => {clause} {post_args})"), "", cr, std::slice::from_ref(&clause));
                o.partial_loop = true;
                out.push(o);
            }
        }
        return Ok(out);
    }
    if lean_may_fault(fir, f) || (called && (!f.ensures.is_empty() || fir.fn_has_target_overrides(&f.name))) {
        out.push(base(Some(LeanTheoremTarget::FnNoFault(f.name.clone())), lean_proof_name(&f.name, "noFault"), format!("∀ «$e», {call} ≠ .error «$e»"), "intro «$e»; ", roots.clone(), &[]));
    }
    for c in &f.ensures {
        let clause = format!("{name}.ensures_{}", c.index);
        let mut clause_roots = roots.clone();
        lean_callees(&c.body, &mut clause_roots);
        out.push(base(Some(LeanTheoremTarget::FnEnsures(f.name.clone(), c.index)), lean_proof_name(&f.name, &format!("ensures_{}_holds", c.index)), format!("SalRt.holds ({call}) (fun «$r» => {clause} {post_args})"), "", clause_roots, std::slice::from_ref(&clause)));
    }
    if called { for (n, s) in lean_call::slice_len_stmts(fir, f, &call) { out.push(base(None, n, s, "", roots.clone(), &[])); } }
    Ok(out)
}

/// The obligations of `law` (one per `ensures` clause).
// @sace-calls lean_binders
// @sace-calls lean_callees
// @sace-calls lean_ref
// @sace-calls lean_proof_name
// @sace-calls lean_unfold_set
// @sace-calls closure_quantified
// @sace-calls expr_quantified
// @sace-calls law_rules
fn lean_law_obligations(fir: &LeanFir<'_>, law: &FirLaw) -> Result<Vec<LeanObligation>, EmitError> {
    let (binders, args, cases) = lean_binders(fir, &law.params)?;
    let name = lean_ref(fir, &law.name);
    let hyps: Vec<String> = law.requires.iter().map(|c| format!("{name}.requires_{} {args}", c.index)).collect();
    let mut roots = BTreeSet::new();
    law.requires.iter().chain(&law.ensures).for_each(|c| lean_callees(&c.body, &mut roots));
    let mut extra: Vec<String> = law.requires.iter().map(|c| format!("{name}.requires_{}", c.index)).collect();
    let calls = lean_call::law_rules(fir, &roots)?;
    let mut out = Vec::new();
    for c in &law.ensures {
        let clause = format!("{name}.ensures_{}", c.index);
        extra.push(clause.clone());
        let oname = if law.ensures.len() == 1 { lean_proof_name(&law.name, "") } else { lean_proof_name(&law.name, &format!("holds_{}", c.index)) };
        let stmt = format!("{} = .ok true", if args.is_empty() { clause.clone() } else { format!("{clause} {args}") });
        let quantified = closure_quantified(fir, &roots)
            || law.requires.iter().chain(std::iter::once(c)).any(|d| expr_quantified(&d.body));
        let (unfold, opaque_override) = lean_unfold_set(fir, None, roots.clone(), &extra);
        out.push(LeanObligation {
            name: oname, binders: binders.clone(), hyps: hyps.clone(), stmt, intro: "", cases: cases.clone(),
            calls: calls.clone(), range_index: None, loop_index: None, quantified, partial_loop: false, opaque_override, induct: None,
            target: Some(LeanTheoremTarget::LawEnsures(law.name.clone(), c.index)), unfold,
        });
        extra.pop();
    }
    Ok(out)
}

/// `o` as a theorem with its `sal_ok` proof.
// @sace-calls finite_u8_proof
// @sace-calls for_ok_alt
// @sace-calls lean_induction_theorem
fn lean_theorem(o: &LeanObligation, prior: &[String], out: &mut String) {
    let hyp_names: Vec<String> = (0..o.hyps.len()).map(|i| format!("«$hreq_{i}»")).collect();
    let mut sig = format!("theorem {}", o.name);
    if !o.binders.is_empty() { let _ = write!(sig, " {}", o.binders); }
    for (h, prop) in hyp_names.iter().zip(&o.hyps) { let _ = write!(sig, " ({h} : {prop} = .ok true)"); }
    if o.induct.as_ref().is_some_and(|(v, eqns)| super::lean_adt::lean_induction_theorem(v, eqns, &o.unfold, &o.stmt, &sig, out)) { return; }
    let mut tactic = String::from(o.intro);
    for (var, pat) in &o.cases {
        let _ = write!(tactic, "rcases {var} with {pat} <;> ");
    }
    let at = if hyp_names.is_empty() { String::new() } else { format!(" at {} ⊢", hyp_names.join(" ")) };
    let (quantified, for_alt) = (o.quantified, if o.stmt.starts_with("∀ «$e», ") { super::lean_expr::lean_loop::for_ok_alt(prior) } else { String::new() });
    // The whole-goal widened-`UInt128` closer runs only when a U128 check is present: a bare
    // contextual `simp_all` over a long unsplit `if` chain exhausts the heartbeats before `sal_ok`.
    let u128 = "(solve | (simp only [SalRt.inRangeU128, SalRt.valU128, SalRt.addOkU128, SalRt.cvtI64U128] at *) <;> simp_all [SalRt.inRangeU128, SalRt.valU128, SalRt.addOkU128, SalRt.cvtI64U128, SalRt.valI64] <;> omega)";
    let nofault = if o.stmt.starts_with("∀ «$e», ") && o.hyps.is_empty() { "(solve | sal_nofault) | " } else { "" };
    let arithmetic = format!("first | {nofault}{u128} | sal_ok{for_alt}");
    let (range_tactic, quant_tactic);
    let close = if o.stmt.starts_with("SalRt.exitWP ") {
        "(first | ((try simp) <;> apply SalRt.exitRule) | (repeat' (first | (with_reducible apply SalRt.exitRule) | (with_reducible intro) | (with_reducible apply And.intro) | (simp only [SalRt.exitWP_ok, SalRt.exitWP_error, SalRt.exitWP_bind, SalRt.exitWP_ite, SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.ite_prop_both, SalRt.ite_prop_false, SalRt.ite_prop_true_r, SalRt.ite_prop_true_l, ite_true, ite_false, ↓reduceIte]) | split))) <;> simp_all [SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64, SalRt.mulOkI64, SalRt.valU128, SalRt.valI128, SalRt.inRangeU128, SalRt.addOkU128, SalRt.subOkU128, SalRt.mulOkU128, SalRt.inRangeI128, SalRt.addOkI128, SalRt.subOkI128, SalRt.mulOkI128] <;> intros <;> (repeat' (first | split | simp_all)) <;> first | trivial | omega | grind"
    } else if o.name.ends_with(".«$total»") {
        "(first | (simp <;> apply «$SalProof».«$vc».rule) | (repeat' (first | (with_reducible apply «$SalProof».«$vc».rule) | (with_reducible intro) | (with_reducible apply And.intro) | (simp only [«$SalProof».«$vc».wp_ok, «$SalProof».«$vc».wp_error, «$SalProof».«$vc».wp_bind, SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.ite_prop_both, SalRt.ite_prop_false, SalRt.ite_prop_true_r, SalRt.ite_prop_true_l, ite_true, ite_false, ↓reduceIte]) | split))) <;> simp_all [SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64, SalRt.mulOkI64, SalRt.valU128, SalRt.valI128, SalRt.inRangeU128, SalRt.addOkU128, SalRt.subOkU128, SalRt.mulOkU128, SalRt.inRangeI128, SalRt.addOkI128, SalRt.subOkI128, SalRt.mulOkI128] <;> intros <;> (repeat' (first | split | simp_all)) <;> first | trivial | omega | grind"
    } else if quantified {
        // Split-free search for isolated loop obligations avoids multiplying
        // grind calls across branches of an unprovable quantified update.
        let finish = if o.name.contains("«$sal_loop") {
            "intros <;> first | omega | grind (ematch := 2)"
        } else {
            "(repeat' (first | (intro) | split | simp_all)) <;> first | omega | grind (ematch := 2) | (refine ⟨0, ?_⟩; simp <;> grind (ematch := 2))"
        };
        let bind_ite = if o.name.contains("«$sal_loop") { "" } else { "SalRt.bind_ite, " };
        quant_tactic = format!("(try simp only [SalRt.bind_ret, SalRt.bind_ok]) <;> (try apply «$SalProof».«$vc».quant_safe) <;> (try simp [{bind_ite}SalRt.indexOk, SalRt.valI64, SalRt.addOkI64, SalRt.subOkI64, SalRt.inRangeI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt] at *) <;> {finish}");
        &quant_tactic
    } else if let Some(index) = &o.range_index {
        // simp rewrites Int.toNat to toNatClampNeg. Expose the integer
        // again only after resolving the checked arithmetic branches.
        range_tactic = format!(
            "first | (solve | (have := Int64.toInt_lt {index}) <;> \
             (repeat' (first | simp_all [SalRt.valI64, SalRt.inRangeU64, SalRt.valU64, SalRt.addOkU64, \
             SalRt.subOkU64, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, Int64.le_iff_toInt_le, \
             Int64.lt_iff_toInt_lt, SalRt.cvtI64U64_toNat] | split at *)) <;> \
             simp only [Int64.toNatClampNeg, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat, \
             SalRt.cvtI64U64_toNat] at * <;> omega) | ({arithmetic})"
        );
        &range_tactic
    } else {
        &arithmetic
    };
    let defs: Vec<_> = o.unfold.iter().map(|name| format!("{name}.eq_def")).collect();
    let direct = format!("simp only [{}]{at} <;> {close}", defs.join(", "));
    // @sace-calls modular
    // @sace-calls holds_modular
    // @sace-calls partial_loop_proof
    // @sace-calls prefers_holds
    if o.partial_loop {
        tactic.push_str(&lean_call::partial_loop_proof(o, prior));
    } else if let Some(proof) = lean_call::prefers_holds(o, prior).then(|| lean_call::holds_modular(o, prior)).flatten() {
        let _ = write!(tactic, "(first | (solve | ({proof})) | ({direct}))");
    } else if let Some(proof) = lean_call::modular(o, prior) {
        if quantified { tactic.push_str(&proof); } else { let _ = write!(tactic, "(first | (solve | ({proof})) | ({direct}))"); }
    } else if let Some(proof) = lean_call::holds_modular(o, prior) {
        let _ = write!(tactic, "(first | (solve | ({proof})) | ({direct}))");
    } else if !o.opaque_override && quantified && o.binders.is_empty() && o.hyps.is_empty() {
        let _ = write!(tactic, "(first | rfl | ({direct}))");
    } else {
        tactic.push_str(&direct);
    }
    if !o.opaque_override && let Some(fin) = lean_call::finite_u8_proof(o) { tactic = format!("first | ({tactic}) | ({fin})"); }
    let _ = writeln!(out, "{sig} :\n    {} := by\n  {tactic}\n", o.stmt);
}

/// `o` as a theorem (see [`lean_theorem`]), recorded in `emitted` with its 1-based line span.
// @sace-calls lean_theorem
fn lean_push_theorem(o: &LeanObligation, out: &mut String, emitted: &mut LeanEmitted) {
    if o.name.contains("«$sal_loop") && o.quantified { out.push_str("set_option maxHeartbeats 30000 in\n"); }
    else if o.partial_loop || o.name.contains(".slice_len_") { out.push_str("set_option maxHeartbeats 60000 in\n"); }
    let (start, at) = (out.matches('\n').count() + 1, out.len());
    lean_theorem(o, &emitted.theorems, out);
    emitted.theorems.push(o.name.clone());
    emitted.theorem_lines.push((start, start + out[at..].trim_end().matches('\n').count()));
}

// @sace-calls lean_obligation_name
/// `o` as an unproved `Prop` definition (never `sorry`).
fn lean_obligation_def(o: &LeanObligation, note: &str, out: &mut String) {
    let mut prop = o.stmt.clone();
    for h in o.hyps.iter().rev() { prop = format!("{h} = .ok true → {prop}"); }
    if !o.binders.is_empty() { prop = format!("∀ {}, {prop}", o.binders); }
    let _ = writeln!(out, "-- {note}\ndef {name} : Prop :=\n  {prop}\n", name = lean_obligation_name(&o.name));
}

/// Every obligation of `fns` and `fir.laws`, appended to `out` and recorded in `emitted`.
// @sace-calls lean_push_theorem
// @sace-calls companion_theorem
// @sace-calls for_ok_rule
// @sace-calls law_modular
pub(super) fn lean_obligations(
    fir: &LeanFir<'_>, fns: &[&FirFn], opts: &super::LeanEmitOptions, per_clause_loops: bool,
    skip: &BTreeSet<String>, out: &mut String, emitted: &mut LeanEmitted,
) -> Result<(), EmitError> {
    let mut items: Vec<(LeanObligation, Option<String>, Option<&str>)> = Vec::new();
    let mut called = BTreeSet::new();
    for f in fns { lean_callees(&f.body, &mut called); }
    for law in &fir.laws { let mut lc = BTreeSet::new(); law.requires.iter().chain(&law.ensures).for_each(|c| lean_callees(&c.body, &mut lc)); called.extend(lc.into_iter().filter(|n| fir.fn_has_target_overrides(n) || fir.function(n).is_some_and(|f| lean_call::law_modular(fir, f)))); }
    let mut seal_at: Vec<(usize, String)> = Vec::new();
    for f in fns {
        items.extend(lean_fn_obligations(fir, f, called.contains(&f.name), per_clause_loops)?.into_iter().map(|o| (o, None, None)));
        if fir.fn_has_target_overrides(&f.name) { seal_at.push((items.len(), lean_ref(fir, &f.name))); }
    }
    for law in &fir.laws {
        let (note, companion) = match &law.proof {
            LawProof::Auto => (None, None),
            LawProof::Tested => (Some(format!("law `{}` is `proof tested`: checked by `sal test`", law.name)), None),
            LawProof::Lean(x) => (None, Some(x.as_str())),
        };
        items.extend(lean_law_obligations(fir, law)?.into_iter().map(|o| (o, note.clone(), companion)));
    }
    super::lean_expr::lean_loop::for_ok_rule(out, emitted, !opts.allow_unproved && items.iter().any(|(o, n, c)| n.is_none() && c.is_none() && o.stmt.starts_with("∀ «$e», ")));
    out.push_str("-- ── proof obligations ──\n\n");
    let mut si = 0;
    let flush_seals = |pos: usize, si: &mut usize, out: &mut String| {
        while *si < seal_at.len() && seal_at[*si].0 == pos { let _ = writeln!(out, "attribute [local irreducible] {}\n", seal_at[*si].1); *si += 1; }
    };
    flush_seals(0, &mut si, out);
    for (idx, (o, note, companion)) in items.iter().enumerate() {
        if !skip.contains(&o.name) {
            match (note, *companion) {
                (_, Some(thm)) => { lean_call::companion_theorem(o, thm, out, emitted)?; emitted.targets.extend(o.target.clone().map(|t| (o.name.clone(), t))); }
                (Some(n), None) => { lean_obligation_def(o, n, out); emitted.obligations.push(lean_obligation_name(&o.name)); }
                (None, None) if opts.allow_unproved || opts.unproved.contains(&o.name) => { lean_obligation_def(o, "unproved (`--allow-unproved`)", out); emitted.obligations.push(lean_obligation_name(&o.name)); }
                (None, None) => { lean_push_theorem(o, out, emitted); emitted.targets.extend(o.target.clone().map(|t| (o.name.clone(), t))); }
            }
        }
        flush_seals(idx + 1, &mut si, out);
    }
    Ok(())
}

fn lean_obligation_name(name: &str) -> String {
    name.strip_suffix('»').map_or_else(|| format!("{name}_obligation"), |base| format!("{base}_obligation»"))
}
