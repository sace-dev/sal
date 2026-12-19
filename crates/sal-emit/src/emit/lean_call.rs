//! Compose checked calls using their preceding theorems, never a specification
//! assumption. A rule is local to the caller and thus to its kernel/axiom check.

use super::{EmitError, FirExpr, FirFn, FirType, LeanFir, LeanObligation, LeanVars, lean_bind_param,
    lean_binders, lean_callees, lean_children, lean_post_args, lean_proof_name, lean_ref, lean_type};
use super::super::lean_expr::lean_loop::{annotated, exiting};
use super::super::lean_names::LEAN_PROOF_NS;
use sal_mir::fir::FirPrim;
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Clone)]
pub(super) struct Rule {
    function: String,
    theorem: String,
    name: String,
    binders: String,
    args: String,
    ty: String,
    post: String,
    requires: Vec<u32>,
    clauses: Vec<String>,
    clause_thms: Vec<String>,
    slice_lens: Vec<(String, String)>,
    total: bool,
    exiting: bool,
}

/// True when `e` contains any loop or `subSlice` (straight-line slice edits preserve length).
fn blocks_slice_len(e: &FirExpr) -> bool {
    matches!(e, FirExpr::ForRange { .. } | FirExpr::While { .. } | FirExpr::Prim { op: FirPrim::SubSlice, .. })
        || lean_children(e).into_iter().any(blocks_slice_len)
}

/// `(index, result_proj, param_name)` for each `edit` `Slice` parameter of a straight-line callee.
// @sace-calls blocks_slice_len
fn edit_slice_specs(f: &FirFn) -> Vec<(usize, String, String)> {
    let mut callees = BTreeSet::new();
    lean_callees(&f.body, &mut callees);
    if annotated(&f.body) || f.ensures.is_empty() || callees.len() > 4 || f.name.starts_with(LEAN_PROOF_NS) || blocks_slice_len(&f.body) {
        return Vec::new();
    }
    let edits = f.params.iter().filter(|p| p.edit).count();
    let mut vars = LeanVars::default();
    let mut seen = 0usize;
    let mut tail = String::from("«$r»");
    let mut out = Vec::new();
    for p in &f.params {
        let arg = lean_bind_param(&mut vars, &p.bind);
        if p.edit {
            seen += 1;
            tail.push_str(".2");
            if matches!(p.bind.ty, FirType::Slice(_)) {
                let proj = if seen == edits { tail.clone() } else { format!("{tail}.1") };
                out.push((out.len(), proj, arg));
            }
        }
    }
    out
}

/// Automatic kernel-checked `sliceLen` preservation obligations for straight-line `edit` slice callees.
// @sace-calls edit_slice_specs
pub(super) fn slice_len_stmts(_fir: &LeanFir<'_>, f: &FirFn, call: &str) -> Vec<(String, String)> {
    edit_slice_specs(f).into_iter().map(|(k, proj, arg)| {
        (
            lean_proof_name(&f.name, &format!("slice_len_{k}")),
            format!("SalRt.holds ({call}) (fun «$r» => .ok (_root_.Decidable.decide (SalRt.sliceLen {proj} = SalRt.sliceLen {arg})))"),
        )
    }).collect()
}

// @sace-calls call_rule
// @sace-calls has_modular_no_fault
pub(super) fn rules(fir: &LeanFir<'_>, caller: &FirFn) -> Result<Vec<Rule>, EmitError> {
    let mut names = BTreeSet::new();
    lean_callees(&caller.body, &mut names);
    names.iter().filter_map(|n| fir.function(n)).filter(|f| annotated(&f.body) || !f.ensures.is_empty() || !f.requires.is_empty() || has_modular_no_fault(f) || fir.fn_has_target_overrides(&f.name))
        .enumerate().map(|(i, f)| call_rule(fir, f, i)).collect()
}

/// Rules for a `law` over `roots`: loop callees (whose bodies the direct proof cannot usefully
/// unfold) and callees with `ensures`, so the law can cite their proved `«$total»` / `noFault` +
/// `ensures_<i>_holds` facts before falling back to unfolding every callee body.
// @sace-calls call_rule
// @sace-calls law_modular
pub(super) fn law_rules(fir: &LeanFir<'_>, roots: &BTreeSet<String>) -> Result<Vec<Rule>, EmitError> {
    roots.iter().filter_map(|n| fir.function(n)).filter(|f| law_modular(fir, f)).enumerate().map(|(i, f)| call_rule(fir, f, i)).collect()
}

/// True when a `law` calling `f` gets a `$call` rule for it (see [`law_rules`]); `f` then also
/// needs its `noFault` theorem even when it cannot fault.
pub(super) fn law_modular(fir: &LeanFir<'_>, f: &FirFn) -> bool {
    annotated(&f.body) || fir.fn_has_target_overrides(&f.name) || !f.ensures.is_empty()
}

/// Failure is excluded separately: holds alone is vacuous on an error.
/// The continuation sees one result, including the complete tuple of edits.
// @sace-calls edit_slice_specs
fn call_rule(fir: &LeanFir<'_>, f: &FirFn, i: usize) -> Result<Rule, EmitError> {
    let function = lean_ref(fir, &f.name);
    let params: Vec<_> = f.params.iter().map(|p| p.bind.clone()).collect();
    let (binders, args, _) = lean_binders(fir, &params)?;
    let mut types = vec![f.ret.clone()];
    types.extend(f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()));
    let ty = if types.len() == 1 { lean_type(fir, &f.ret)? } else { lean_type(fir, &FirType::Tuple(types))? };
    let post = lean_post_args(f)?;
    let total = annotated(&f.body);
    let theorem = lean_proof_name(&f.name, if total { "«$total»" } else { "noFault" });
    let requires = f.requires.iter().map(|c| c.index).collect();
    let clauses = f.ensures.iter().map(|c| format!("{function}.ensures_{}", c.index)).collect();
    let clause_thms = f.ensures.iter().map(|c| lean_proof_name(&f.name, &format!("ensures_{}_holds", c.index))).collect();
    let slice_lens = edit_slice_specs(f).into_iter().map(|(k, proj, arg)| {
        (lean_proof_name(&f.name, &format!("slice_len_{k}")), format!("SalRt.sliceLen {proj} = SalRt.sliceLen {arg}"))
    }).collect();
    Ok(Rule {
        function, theorem, name: format!("«$call{i}»"), binders, args, ty, post,
        requires, clauses, clause_thms, slice_lens, total, exiting: exiting(&f.body),
    })
}

fn rule_proof(r: &Rule, prior: &[String]) -> String {
    let mut proof = format!("have {} {} («$k» : {} → Prop)", r.name, r.binders, r.ty);
    let mut actual = r.args.clone();
    for j in &r.requires {
        let _ = write!(proof, " («$pre{j}» : {}.requires_{j} {} = .ok true)", r.function, r.args);
        let _ = write!(actual, " «$pre{j}»");
    }
    let active_clauses: Vec<_> = r.clauses.iter().zip(&r.clause_thms).filter(|(_, t)| r.total || prior.contains(t)).collect();
    let active_lens: Vec<_> = r.slice_lens.iter().filter(|(t, _)| prior.contains(t)).collect();
    let call = if r.args.is_empty() { r.function.clone() } else { format!("{} {}", r.function, r.args) };
    let _ = write!(proof, " («$next» : ∀ «$r» : {}, {call} = .ok «$r» → ", r.ty);
    for (clause, _) in &active_clauses {
        let _ = write!(proof, "{clause} {} = .ok true → ", r.post);
    }
    for (_, prop) in &active_lens {
        let _ = write!(proof, "{prop} → ");
    }
    let _ = write!(proof, "«$k» «$r») : SalRt.exitWP ({call}) «$k» := (by (have «$safe» := {} {actual}; ", r.theorem);
    if !r.total {
        for (idx, (_, t)) in active_clauses.iter().enumerate() {
            let _ = write!(proof, "have «$post{idx}» := {t} {actual}; ");
        }
        for (idx, (t, _)) in active_lens.iter().enumerate() {
            let _ = write!(proof, "have «$slen{idx}» := {t} {actual}; ");
        }
    }
    let _ = write!(proof, "cases «$eq» : {call} <;> simp only [«$eq», SalRt.exitWP_ok, SalRt.exitWP_error, SalRt.holds_ok, SalRt.holds_error");
    if r.total && !r.exiting {
        proof.push_str(", «$SalProof».«$vc».wp_ok, «$SalProof».«$vc».wp_error");
    }
    if r.total {
        if active_clauses.is_empty() {
            proof.push_str("] at * <;> first | (exact False.elim «$safe») | (exact «$next» _ rfl)))");
        } else {
            let hs: Vec<String> = (0..active_clauses.len()).map(|k| format!("«$h{k}»")).collect();
            let _ = write!(proof, "] at * <;> first | (exact False.elim «$safe») | (rcases «$safe» with ⟨_, {}⟩; exact «$next» _ rfl {})))", hs.join(", "), hs.join(" "));
        }
    } else if active_lens.is_empty() {
        proof.push_str("] at * <;> first | (apply «$next» <;> first | exact rfl | with_reducible assumption) | exact «$safe» _ rfl))");
    } else {
        let slens: Vec<String> = (0..active_lens.len()).map(|k| format!("«$slen{k}»")).collect();
        let _ = write!(proof, "] at * <;> first | (apply «$next» <;> (try simp only [Except.ok.injEq, decide_eq_true_eq] at {}) <;> first | exact rfl | with_reducible assumption) | exact «$safe» _ rfl))", slens.join(" "));
    }
    proof
}

const HOLDS: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (p : α → Except SalRt.SalFault Bool), SalRt.exitWP x (fun r => p r = .ok true) → SalRt.holds x p from by intro α x p; cases x <;> simp)";
const SAFE: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (e : SalRt.SalFault), SalRt.exitWP x (fun _ => True) → x ≠ .error e from by intro α x e; cases x <;> simp)";
const HBIND: &str = "have «$hbind» {α β : Type} (x : Except SalRt.SalFault α) (f : α → Except SalRt.SalFault β) (p : β → Except SalRt.SalFault Bool) (h : ∀ a, x = .ok a → SalRt.holds (f a) p) : SalRt.holds (SalRt.bind x f) p := (by cases hx : x <;> simp only [SalRt.bind_ok, SalRt.bind_error, SalRt.holds_error] <;> first | trivial | exact h _ hx)";

fn holds_rule_proof(r: &Rule, i: usize, prior: &[String], ok_mode: bool) -> Option<(String, String, Vec<String>)> {
    let active_clauses: Vec<_> = r.clauses.iter().zip(&r.clause_thms).filter(|(_, t)| prior.contains(t)).collect();
    let active_lens: Vec<_> = r.slice_lens.iter().filter(|(t, _)| prior.contains(t)).collect();
    if active_clauses.is_empty() && active_lens.is_empty() {
        return None;
    }
    let hname = format!("«${}call{i}»", if ok_mode { "ok" } else { "h" });
    let mut actual = r.args.clone();
    let mut proof = if ok_mode {
        format!("have {hname} {} («$k» : {} → Prop)", r.binders, r.ty)
    } else {
        format!("have {hname} {{β : Type}} {} («$f» : {} → Except SalRt.SalFault β) («$p» : β → Except SalRt.SalFault Bool)", r.binders, r.ty)
    };
    for j in &r.requires {
        let _ = write!(proof, " («$pre{j}» : {}.requires_{j} {} = .ok true)", r.function, r.args);
        let _ = write!(actual, " «$pre{j}»");
    }
    let _ = write!(proof, " («$next» : ∀ «$r» : {}, ", r.ty);
    for (clause, _) in &active_clauses {
        let _ = write!(proof, "{clause} {} = .ok true → ", r.post);
    }
    for (_, prop) in &active_lens {
        let _ = write!(proof, "{prop} → ");
    }
    let call = if r.args.is_empty() { r.function.clone() } else { format!("{} {}", r.function, r.args) };
    let ret = if ok_mode {
        format!("«$k» «$r») : «$SalProof».«$vc».okP ({call}) «$k» := (by (")
    } else {
        format!("SalRt.holds («$f» «$r») «$p») : SalRt.holds (SalRt.bind ({call}) «$f») «$p» := (by (")
    };
    proof.push_str(&ret);
    let mut args_out = Vec::new();
    for (k, (_, t)) in active_clauses.iter().enumerate() {
        let _ = write!(proof, "have «$p{k}» := {t} {actual}; ");
        args_out.push(format!("«$p{k}»"));
    }
    let mut slens = Vec::new();
    for (k, (t, _)) in active_lens.iter().enumerate() {
        let _ = write!(proof, "have «$slen{k}» := {t} {actual}; ");
        slens.push(format!("«$slen{k}»"));
        args_out.push(format!("«$slen{k}»"));
    }
    let slen_simp = if slens.is_empty() { String::new() } else { format!("simp only [Except.ok.injEq, decide_eq_true_eq] at {}; ", slens.join(" ")) };
    if ok_mode {
        let _ = write!(proof, "cases «$eq» : {call} <;> simp only [«$eq», «$SalProof».«$vc».okP_ok, «$SalProof».«$vc».okP_error, SalRt.holds_ok, SalRt.holds_error] at * <;> first | trivial | ({slen_simp}exact «$next» _ {})))", args_out.join(" "));
    } else {
        let _ = write!(proof, "cases «$eq» : {call} <;> simp only [«$eq», SalRt.bind_ok, SalRt.bind_error, SalRt.holds_ok, SalRt.holds_error] at * <;> first | trivial | ({slen_simp}exact «$next» _ {})))", args_out.join(" "));
    }
    let clause_defs = active_clauses.into_iter().map(|(c, _)| format!("{c}.eq_def")).collect();
    Some((hname, proof, clause_defs))
}

/// True when a `SalRt.holds` goal calls a callee whose own theorem is absent from `prior` while
/// one of its `ensures_<i>_holds` clause theorems is present: prefer [`holds_modular`] then.
pub(super) fn prefers_holds(o: &LeanObligation, prior: &[String]) -> bool {
    o.stmt.starts_with("SalRt.holds ")
        && o.calls.iter().any(|c| !prior.contains(&c.theorem) && c.clause_thms.iter().any(|t| prior.contains(t)))
}

/// Partial-correctness modular proof for `SalRt.holds` goals when at least one callee lacks
/// `noFault`/`$total` (cites only `ensures_<i>_holds` and `slice_len_<k>` in `prior`).
// @sace-calls holds_rule_proof
pub(super) fn holds_modular(o: &LeanObligation, prior: &[String]) -> Option<String> {
    if !o.stmt.starts_with("SalRt.holds ") || o.calls.is_empty() || o.calls.len() > 4 || o.quantified {
        return None;
    }
    let mut rules = Vec::new();
    let mut used_fns = BTreeSet::new();
    let mut clause_defs = Vec::new();
    for (i, c) in o.calls.iter().enumerate() {
        if let Some((hname, hproof, cdefs)) = holds_rule_proof(c, i, prior, false) {
            used_fns.insert(c.function.as_str());
            clause_defs.extend(cdefs);
            rules.push((hname, hproof));
        }
    }
    if rules.is_empty() {
        return None;
    }
    let defs: Vec<_> = o.unfold.iter().filter(|n| !used_fns.contains(n.as_str())).map(|n| format!("{n}.eq_def")).collect();
    let hite = "have «$hite» {α : Type} {c : Prop} [d : Decidable c] (a b : Except SalRt.SalFault α) (p : α → Except SalRt.SalFault Bool) (h1 : c → SalRt.holds a p) (h2 : ¬c → SalRt.holds b p) : SalRt.holds (if c then a else b) p := (by cases d with | isTrue h => simpa [h] using h1 h | isFalse h => simpa [h] using h2 h)";
    let htail = "have «$htail» {α : Type} (x : Except SalRt.SalFault α) (p : α → Except SalRt.SalFault Bool) (h : SalRt.holds (SalRt.bind x .ok) p) : SalRt.holds x p := (by cases x <;> exact h)";
    let mut proof = format!("{HBIND}; {hite}; {htail}; ");
    let mut apply = String::new();
    let mut clears = vec!["«$hbind»".to_string(), "«$hite»".to_string(), "«$htail»".to_string()];
    for (hname, hproof) in &rules {
        let _ = write!(proof, "{hproof}; ");
        let _ = write!(apply, " | (with_reducible apply {hname}) | (with_reducible apply «$htail»; with_reducible apply {hname})");
        clears.push(hname.clone());
    }
    let _ = write!(proof, "simp only [{}] at * <;> ", defs.join(", "));
    proof.push_str("(repeat' (first");
    proof.push_str(&apply);
    let _ = write!(proof, " | (with_reducible apply «$hbind») | (with_reducible apply «$hite») | (with_reducible intro) | (with_reducible assumption) | (simp only [SalRt.holds_ok, SalRt.holds_error]) | split)) <;> (try clear {}) <;> ", clears.join(" "));
    let _ = write!(proof, "(try simp only [{}SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.bind_ite, SalRt.ite_err_eq_ok, SalRt.ite_false_eq_ok, SalRt.ite_bool_false, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq] at *) <;> ", if clause_defs.is_empty() { String::new() } else { format!("{}, ", clause_defs.join(", ")) });
    proof.push_str("(try simp [SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt] at *) <;> try (first | trivial | omega | grind (ematch := 2) | ((try simp [Int64.toInt_inj.symm, Int64.toInt_add] at *) <;> grind (ematch := 2)))");
    Some(proof)
}

/// Decoupled per-clause `ensures_<i>_holds` proof for non-exiting annotated loops via `holds_loop` + `okP`.
// @sace-calls holds_rule_proof
pub(super) fn partial_loop_proof(o: &LeanObligation, prior: &[String]) -> String {
    let mut ok_rules = Vec::new();
    let mut used_fns = BTreeSet::new();
    let mut clause_defs = Vec::new();
    for (i, c) in o.calls.iter().enumerate() {
        if let Some((hname, hproof, cdefs)) = holds_rule_proof(c, i, prior, true) {
            used_fns.insert(c.function.as_str());
            clause_defs.extend(cdefs);
            ok_rules.push((hname, hproof));
        }
    }
    let mut defs: Vec<_> = o.unfold.iter().filter(|n| !used_fns.contains(n.as_str())).map(|n| format!("{n}.eq_def")).collect();
    defs.extend(clause_defs);
    let mut proof = String::new();
    let mut apply = String::new();
    let mut clears = Vec::new();
    for (hname, hproof) in &ok_rules {
        let _ = write!(proof, "{hproof}; ");
        let _ = write!(apply, " | (with_reducible apply {hname})");
        clears.push(hname.clone());
    }
    let _ = write!(proof, "simp only [{}, SalRt.bind_assoc, SalRt.bind_ok] at * <;> apply «$SalProof».«$vc».holds_loop <;> (try trivial) <;> intros", defs.join(", "));
    proof.push_str(" <;> (try simp only [«$SalProof».«$vc».okP_ok, «$SalProof».«$vc».okP_error, «$SalProof».«$vc».okP_bind, «$SalProof».«$vc».okP_ite, «$SalProof».«$vc».both_iff, SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.bind_ite, SalRt.ite_err_eq_ok, SalRt.ite_false_eq_ok, SalRt.ite_bool_false, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq] at *)");
    if !ok_rules.is_empty() {
        proof.push_str(" <;> (try (repeat' (first");
        proof.push_str(&apply);
        proof.push_str(" | (with_reducible intro) | (with_reducible apply And.intro) | (simp only [«$SalProof».«$vc».okP_ok, «$SalProof».«$vc».okP_error, «$SalProof».«$vc».okP_bind, «$SalProof».«$vc».okP_ite, ite_true, ite_false, ↓reduceIte, SalRt.ite_prop_both, SalRt.ite_prop_true_r, SalRt.ite_prop_true_l]) | split)))");
        let _ = write!(proof, " <;> (try clear {})", clears.join(" "));
    }
    proof.push_str(" <;> (try simp_all [SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt]) <;> try (first | trivial | omega | grind (ematch := 2) | ((try simp [Int64.toInt_inj.symm, Int64.toInt_add] at *) <;> grind (ematch := 2)))");
    proof
}

/// Modular `SalRt.exitWP` proof using callee theorems and linear bind/ok/ite peeling (`«$ebind»`,
/// `«$eok»`, `«$eite»`) so chained straight-line calls avoid nested `congrArg`/`Eq.mpr` blowups.
// @sace-calls rule_proof
pub(super) fn modular(o: &LeanObligation, prior: &[String]) -> Option<String> {
    let active: Vec<&Rule> = o.calls.iter().filter(|c| {
        prior.contains(&c.theorem)
            && (!o.quantified || c.total || !c.clauses.is_empty() || !c.requires.is_empty() || !c.slice_lens.is_empty())
    }).collect();
    if active.is_empty() {
        return None;
    }
    let mut defs: Vec<_> = o.unfold.iter().filter(|n| !active.iter().any(|c| c.function == **n))
        .map(|n| format!("{n}.eq_def")).collect();
    let ebind = "have «$ebind» {α β : Type} (x : Except SalRt.SalFault α) (f : α → Except SalRt.SalFault β) (k : β → Prop) (h : SalRt.exitWP x (fun a => SalRt.exitWP (f a) k)) : SalRt.exitWP (SalRt.bind x f) k := (by rw [SalRt.exitWP_bind]; exact h)";
    let eok = "have «$eok» {α : Type} (a : α) (k : α → Prop) (h : k a) : SalRt.exitWP (.ok a) k := (by rw [SalRt.exitWP_ok]; exact h)";
    let eite = "have «$eite» {α : Type} {c : Prop} [d : Decidable c] (a b : Except SalRt.SalFault α) (k : α → Prop) (h1 : c → SalRt.exitWP a k) (h2 : ¬c → SalRt.exitWP b k) : SalRt.exitWP (if c then a else b) k := (by cases d with | isTrue h => simpa [h] using h1 h | isFalse h => simpa [h] using h2 h)";
    let mut proof = format!("{ebind}; {eok}; {eite}; ");
    let mut apply = String::new();
    for c in &active {
        defs.extend(c.clauses.iter().zip(&c.clause_thms).filter(|(_, t)| c.total || prior.contains(t)).map(|(n, _)| format!("{n}.eq_def")));
        let _ = write!(proof, "{}; ", rule_proof(c, prior));
        let _ = write!(apply, " | (with_reducible apply {})", c.name);
    }
    // A law clause `c args = .ok true` is the exit-WP goal `exitWP (c args) (· = true)`.
    let law = !o.name.ends_with(".«$total»") && o.stmt.ends_with(" = .ok true") && !o.stmt.starts_with("SalRt.");
    let is_exit = o.stmt.starts_with("SalRt.exitWP ");
    let start = if law {
        "rw [← SalRt.true_wp]"
    } else if is_exit {
        "(first | ((try simp) <;> apply SalRt.exitRule) | skip)"
    } else if o.name.ends_with(".«$total»") {
        "simp <;> apply «$SalProof».«$vc».rule <;> (try simp only [«$SalProof».«$vc».wp_exit])"
    } else if o.stmt.starts_with("SalRt.holds ") { HOLDS } else { SAFE };
    let loop_rule = if is_exit { " | (with_reducible apply SalRt.exitRule)" } else { "" };
    let simp_step = if is_exit || law || !o.stmt.starts_with("SalRt.holds ") {
        "simp [-Bool.forall_bool, -SalRt.exitWP_bind, -SalRt.exitWP_ok, -SalRt.bind_ok, SalRt.exitWP_ite]"
    } else {
        "simp [-Bool.forall_bool, -SalRt.exitWP_bind, -SalRt.exitWP_ok, -SalRt.bind_ok]"
    };
    let _ = write!(proof, "simp only [{}] at * <;> {start} <;> ", defs.join(", "));
    // Unpack checked conjunctions in hypotheses without exponential case splitting.
    if !o.quantified && !o.hyps.is_empty() {
        let hreqs: Vec<String> = (0..o.hyps.len()).map(|i| format!("«$hreq_{i}»")).collect();
        let _ = write!(
            proof,
            "(try simp only [SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.bind_ite, SalRt.ite_err_eq_ok, SalRt.ite_false_eq_ok, SalRt.ite_bool_false, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq] at {}) <;> ",
            hreqs.join(" "),
        );
    }
    // Keep quantified Bool arguments intact and peel `exitWP` binds linearly via
    // `«$ebind»`/`«$eok»`/`«$eite»` instead of nested `congrArg`/`Eq.mpr` simp proofs.
    proof.push_str("(try simp [-Bool.forall_bool, -SalRt.exitWP_bind, -SalRt.exitWP_ok, -SalRt.bind_ok, SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64] at *) <;> intros <;> (repeat' (first");
    proof.push_str(loop_rule);
    proof.push_str(&apply);
    let _ = write!(proof, " | (with_reducible apply «$ebind») | (with_reducible apply «$eok») | (with_reducible apply «$eite») | (with_reducible intro) | (with_reducible assumption) | (with_reducible apply And.intro) | (exact True.intro) | {simp_step} | split)) <;> (try clear «$ebind» «$eok» «$eite») <;> ");
    for c in &active {
        let _ = write!(proof, "(try clear {}) <;> ", c.name);
    }
    if o.quantified {
        proof.push_str("(try simp [SalRt.subOkU64_nat, SalRt.subOkU64, SalRt.inRangeU64, SalRt.valU64, SalRt.nonZeroU64, SalRt.inRangeU8, SalRt.addOkU64_nat, SalRt.cvtU32I64_toInt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_sub, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, SalRt.inRangeU128, SalRt.valU128, SalRt.addOkU128, SalRt.cvtI64U128, SalRt.cvtU64U128, SalRt.valI64, SalRt.nonZeroI64, SalRt.divOkI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, BitVec.le_def, SalRt.ltU128_iff, BitVec.toNat_add, BitVec.toNat_ofInt] at *) <;> ");
        proof.push_str("try (first | omega | grind (ematch := 3) [Nat.and_le_right, SalRt.bind_ok, UInt64.toNat_inj.symm, Int64.toInt_inj.symm])");
        return Some(proof);
    }
    proof.push_str("(try simp only [SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.bind_ite, SalRt.ite_err_eq_ok, SalRt.ite_false_eq_ok, SalRt.ite_bool_false, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq] at *) <;> ");
    proof.push_str("(try simp [SalRt.subOkU64_nat, SalRt.inRangeU64, SalRt.valU64, SalRt.nonZeroU64, SalRt.countOk, SalRt.inRangeU8, SalRt.addOkU64_nat, SalRt.mulOkU64_nat, SalRt.subOkU32, SalRt.inRangeU32, SalRt.valU32, SalRt.cvtU32I64_toInt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.toNat_div, UInt64.toNat_sub, UInt64.toNat_ofNat, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Int.toNat_natCast, Nat.reduceMod, Nat.reducePow, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.toNat_ofNat, SalRt.inRangeU128, SalRt.valU128, SalRt.addOkU128, SalRt.cvtI64U128, SalRt.cvtU64U128, SalRt.valI64, SalRt.nonZeroI64, SalRt.divOkI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, BitVec.le_def, SalRt.ltU128_iff, BitVec.toNat_add, BitVec.toNat_ofInt] at *) <;> ");
    if let Some(index) = &o.loop_index {
        let _ = write!(
            proof,
            "(try simp_all only [UInt64.toNat_inj.symm, Int64.toNatClampNeg, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_mod, UInt64.toNat_ofNat, SalRt.cvtI64U64_toNat]) <;> (try have := Int64.toInt_lt {index}) <;> ",
        );
    }
    proof.push_str("try (first | exact True.intro | omega | (open scoped SalRt SalRt.Bits in grind (ematch := 2) [Nat.and_le_right, SalRt.bind_ok, UInt64.toNat_lt, UInt32.toNat_lt, UInt64.toNat_inj.symm, Int64.toInt_inj.symm]))");
    Some(proof)
}

/// Finite-domain fallback for a `law` over one `UInt8` (no `requires`): the kernel evaluates
/// the clause on all 256 values (`decide +kernel`, no native evaluation, no extra axioms) and
/// the result is instantiated at the binder. A false clause still fails: `decide` finds `false`.
pub(super) fn finite_u8_proof(o: &LeanObligation) -> Option<String> {
    let var = o.binders.strip_prefix('(')?.strip_suffix(" : UInt8)")?;
    if !o.hyps.is_empty() || o.quantified || !o.cases.is_empty() || var.contains([' ', '(', ')', ':']) {
        return None;
    }
    let clause = o.stmt.strip_suffix(&format!(" {var} = .ok true"))?;
    Some(format!(
        "have «$fin» : ∀ «$n», «$n» < 256 → (match {clause} (UInt8.ofNat «$n») with | .ok true => true | _ => false) = true := (by decide +kernel); \
         have «$h» := «$fin» {var}.toNat {var}.toNat_lt; simp only [UInt8.ofNat_toNat] at «$h»; \
         split at «$h» <;> first | assumption | exact absurd «$h» (by decide)"
    ))
}

/// True when `f` can have a standalone modular `.noFault` rule: any normal helper returning a
/// scalar, record or choice (e.g. `Option<OrderKey>`), so callers cite its theorem instead of
/// unfolding its body again.
fn has_modular_no_fault(f: &FirFn) -> bool {
    !f.name.starts_with(LEAN_PROOF_NS) && !super::lean_is_eq_helper(&f.name)
        && matches!(f.ret, FirType::Int(_) | FirType::Decimal | FirType::Bool | FirType::Record(_) | FirType::Choice(_))
}

// @sace-calls lean_unsupported
/// The law obligation `o` (`proof lean thm`) as a real theorem whose proof is exactly the
/// companion `thm`: the kernel checks that `thm` proves the law's own statement, so a missing
/// or mismatched companion is a Lean error, never an unchecked `Prop` (`sorry` is refused).
pub(super) fn companion_theorem(o: &LeanObligation, thm: &str, out: &mut String, emitted: &mut super::LeanEmitted) -> Result<(), EmitError> {
    let ident = |s: &str| s.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !thm.split('.').all(ident) || thm.split('.').any(|s| s == "sorry") {
        return Err(super::lean_unsupported(format!("companion theorem name `{thm}`")));
    }
    let mut sig = format!("theorem {}", o.name);
    if !o.binders.is_empty() {
        let _ = write!(sig, " {}", o.binders);
    }
    for (i, prop) in o.hyps.iter().enumerate() {
        let _ = write!(sig, " («$hreq_{i}» : {prop} = .ok true)");
    }
    let (start, at) = (out.matches('\n').count() + 1, out.len());
    let _ = writeln!(out, "{sig} :\n    {} := by\n  first | exact {thm} | (apply {thm} <;> assumption)\n", o.stmt);
    emitted.theorems.push(o.name.clone());
    emitted.theorem_lines.push((start, start + out[at..].trim_end().matches('\n').count()));
    Ok(())
}
