//! Compose checked calls using their preceding theorems, never a specification
//! assumption. A rule is local to the caller and thus to its kernel/axiom check.

use super::{EmitError, FirFn, FirType, LeanFir, LeanObligation, lean_binders, lean_callees,
    lean_post_args, lean_proof_name, lean_ref, lean_type};
use super::super::lean_expr::lean_loop::annotated;
use std::collections::BTreeSet;
use std::fmt::Write as _;

#[derive(Clone)]
pub(super) struct Rule {
    function: String,
    theorem: String,
    name: String,
    proof: String,
    clauses: Vec<String>,
}

// @sace-calls call_rule
pub(super) fn rules(fir: &LeanFir<'_>, caller: &FirFn) -> Result<Vec<Rule>, EmitError> {
    let mut names = BTreeSet::new();
    lean_callees(&caller.body, &mut names);
    names.iter().filter_map(|n| fir.function(n)).filter(|f| !f.ensures.is_empty() || (!f.requires.is_empty() && super::lean_may_fault(fir, f)))
        .enumerate().map(|(i, f)| call_rule(fir, f, i)).collect()
}

/// Failure is excluded separately: holds alone is vacuous on an error.
/// The continuation sees one result, including the complete tuple of edits.
fn call_rule(fir: &LeanFir<'_>, f: &FirFn, i: usize) -> Result<Rule, EmitError> {
    let function = lean_ref(fir, &f.name);
    let params: Vec<_> = f.params.iter().map(|p| p.bind.clone()).collect();
    let (binders, args, _) = lean_binders(fir, &params)?;
    let mut types = vec![f.ret.clone()];
    types.extend(f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()));
    let ty = if types.len() == 1 { lean_type(fir, &f.ret)? } else { lean_type(fir, &FirType::Tuple(types))? };
    let post = lean_post_args(f)?;
    let name = format!("«$call{i}»");
    let mut proof = format!("have {name} {binders} («$k» : {ty} → Prop)");
    let mut actual = args.clone();
    for c in &f.requires {
        let j = c.index;
        let _ = write!(proof, " («$pre{j}» : {function}.requires_{j} {args} = .ok true)");
        let _ = write!(actual, " «$pre{j}»");
    }
    let clauses: Vec<_> = f.ensures.iter().map(|c| format!("{function}.ensures_{}", c.index)).collect();
    let _ = write!(proof, " («$next» : ∀ «$r» : {ty}, ");
    for clause in &clauses {
        let _ = write!(proof, "{clause} {post} = .ok true → ");
    }
    let call = format!("{function} {args}");
    let _ = write!(proof, "«$k» «$r») : SalRt.exitWP ({call}) «$k» := (by (");
    let total = annotated(&f.body);
    let theorem = lean_proof_name(&f.name, if total { "«$total»" } else { "noFault" });
    let _ = write!(proof, "have «$safe» := {theorem} {actual}; ");
    if !total {
        for c in &f.ensures {
            let t = lean_proof_name(&f.name, &format!("ensures_{}_holds", c.index));
            let _ = write!(proof, "have «$post{}» := {t} {actual}; ", c.index);
        }
    }
    let _ = write!(proof, "cases «$eq» : {call} <;> simp only [«$eq», SalRt.exitWP_ok, SalRt.exitWP_error, SalRt.holds_ok, SalRt.holds_error");
    if total && !super::super::lean_expr::lean_loop::exiting(&f.body) {
        proof.push_str(", «$SalProof».«$vc».wp_ok, «$SalProof».«$vc».wp_error");
    }
    if total {
        proof.push_str("] at * <;> first | (exact False.elim «$safe») | (apply «$next» <;> simp only [and_true, true_and] at «$safe» <;> grind)))");
    } else {
        proof.push_str("] at * <;> first | (apply «$next» <;> with_reducible assumption) | exact «$safe» _ rfl))");
    }
    Ok(Rule { function, theorem, name, proof, clauses })
}

const HOLDS: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (p : α → Except SalRt.SalFault Bool), SalRt.exitWP x (fun r => p r = .ok true) → SalRt.holds x p from by intro α x p; cases x <;> simp)";
const SAFE: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (e : SalRt.SalFault), SalRt.exitWP x (fun _ => True) → x ≠ .error e from by intro α x e; cases x <;> simp)";

pub(super) fn modular(o: &LeanObligation, prior: &[String]) -> Option<String> {
    if o.calls.is_empty() || o.calls.iter().any(|c| !prior.contains(&c.theorem)) {
        return None;
    }
    let mut defs: Vec<_> = o.unfold.iter().filter(|n| !o.calls.iter().any(|c| c.function == **n))
        .map(|n| format!("{n}.eq_def")).collect();
    let mut proof = String::new();
    let mut apply = String::new();
    for c in &o.calls {
        defs.extend(c.clauses.iter().map(|n| format!("{n}.eq_def")));
        let _ = write!(proof, "{}; ", c.proof);
        let _ = write!(apply, " | (with_reducible apply {})", c.name);
    }
    let start = if o.stmt.starts_with("SalRt.exitWP ") {
        "(try simp) <;> apply SalRt.exitRule"
    } else if o.name.ends_with(".«$total»") {
        "simp <;> apply «$SalProof».«$vc».rule <;> (try simp only [«$SalProof».«$vc».wp_exit])"
    } else if o.stmt.starts_with("SalRt.holds ") { HOLDS } else { SAFE };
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
    // Keep quantified Bool arguments intact until the continuation rule
    // matches. Normalize wide arithmetic only after splitting the checks.
    proof.push_str("(try simp [-Bool.forall_bool, SalRt.valI64, SalRt.indexOk, SalRt.inRangeI64, SalRt.addOkI64, SalRt.subOkI64] at *) <;> intros <;> (repeat' (first");
    proof.push_str(&apply);
    proof.push_str(" | (with_reducible intro) | (with_reducible assumption) | (with_reducible apply And.intro) | simp [-Bool.forall_bool] | split)) <;> ");
    for c in &o.calls {
        let _ = write!(proof, "(try clear {}) <;> ", c.name);
    }
    if !o.quantified {
        proof.push_str("(try simp only [SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.bind_ite, SalRt.ite_err_eq_ok, SalRt.ite_false_eq_ok, SalRt.ite_bool_false, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq] at *) <;> ");
    }
    proof.push_str("(try simp [SalRt.subOkU64, SalRt.inRangeU64, SalRt.valU64, SalRt.inRangeU8, SalRt.addOkU64_nat, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, SalRt.inRangeU128, SalRt.valU128, SalRt.addOkU128, SalRt.cvtI64U128, SalRt.valI64, SalRt.nonZeroI64, SalRt.divOkI64, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofInt] at *) <;> ");
    if !o.quantified && let Some(index) = &o.loop_index {
        let _ = write!(
            proof,
            "(try simp_all only [UInt64.toNat_inj.symm, Int64.toNatClampNeg, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_and, UInt64.toNat_mod, UInt64.toNat_ofNat, SalRt.cvtI64U64_toNat]) <;> (try have := Int64.toInt_lt {index}) <;> ",
        );
    }
    proof.push_str("try (first | omega | grind (ematch := 3) [Nat.and_le_right])");
    Some(proof)
}
