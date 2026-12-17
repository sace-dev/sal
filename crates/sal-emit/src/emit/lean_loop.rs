//! Total loop extraction. The generated rule quantifies over the entire state;
//! only the initial-state premise sees the initializer.

use super::{EmitError, FirBind, FirExpr, FirType, LeanExprCx, int_lean, int_tag, lean_args, lean_bind_local,
    lean_bind_pattern, lean_binds_type, lean_expr_arg, lean_indent, lean_monadic, lean_temp, lean_type_of, lean_unsupported};
use sal_mir::fir::FirPrim;
use sal_core::numeric::IntWidth;

pub(super) fn step_tag(e: &FirExpr) -> Option<&'static str> {
    let FirExpr::Prim { op, .. } = e else { return None };
    match op {
        FirPrim::LoopNext => Some("next"),
        FirPrim::LoopBreak => Some("stop"),
        FirPrim::LoopReturn => Some("done"),
        _ => None,
    }
}

pub(in crate::emit::lean) fn exiting(e: &FirExpr) -> bool {
    step_tag(e).is_some() || super::lean_children(e).into_iter().any(exiting)
}

pub(in crate::emit::lean) fn annotated(e: &FirExpr) -> bool {
    matches!(e, FirExpr::While { .. }) || matches!(e, FirExpr::ForRange { invariants, state, .. }
        if !invariants.is_empty() || state.iter().any(|b| matches!(b.ty, FirType::Slice(_))))
        || super::lean_children(e).into_iter().any(annotated)
}

fn measure(cx: &mut LeanExprCx<'_>, rank: &FirExpr) -> Result<String, EmitError> {
    let expr = lean_monadic(cx, rank)?;
    let mut leaf = rank;
    loop {
        match leaf {
            FirExpr::Check { then, .. } | FirExpr::Ret(then) | FirExpr::Let { body: then, .. } | FirExpr::Ite { then_e: then, .. } => leaf = then,
            FirExpr::Match { arms, .. } if !arms.is_empty() => leaf = &arms[0].body,
            _ => break,
        }
    }
    let Some(FirType::Int(w)) = lean_type_of(cx, leaf) else { return Err(lean_unsupported("non-integer measure")) };
    Ok(format!("SalRt.bind ({} : Except SalRt.SalFault {}) fun «$r» => .ok (SalRt.val{} «$r»)", lean_indent(&expr, 2), int_lean(w), int_tag(w)))
}

/// Whether `e` reads variable `v`.
fn mentions(e: &FirExpr, v: sal_mir::fir::FirVar) -> bool {
    matches!(e, FirExpr::Var(x) if *x == v) || super::lean_children(e).into_iter().any(|c| mentions(c, v))
}

fn checks(cx: &mut LeanExprCx<'_>, invariants: &[FirExpr]) -> Result<String, EmitError> {
    let mut tests = String::from(".ok true");
    for inv in invariants.iter().rev() {
        let clause = lean_indent(&lean_monadic(cx, inv)?, 2);
        tests = format!("«$SalProof».«$vc».both ({clause}) (fun _ =>\n  {})", lean_indent(&tests, 2));
    }
    Ok(tests)
}

// @sace-calls mentions
pub(super) fn annotated_loop(cx: &mut LeanExprCx<'_>, e: &FirExpr, after: Option<(&[FirBind], &FirExpr)>) -> Result<String, EmitError> {
    let (state, init, invariants, body) = match e {
        FirExpr::While { state, init, invariants, body, .. } | FirExpr::ForRange { state, init, invariants, body, .. } =>
            (state, init, invariants, body),
        _ => return Err(lean_unsupported("missing loop")),
    };
    let mut initial = match init.as_slice() {
        [x] => lean_expr_arg(cx, x)?,
        xs => format!("({})", lean_args(cx, xs)?.join(", ")),
    };
    let payload = lean_binds_type(cx.fir, state)?;
    let mut ty = payload.clone();
    let st = lean_temp(&mut cx.vars);
    let pat = lean_bind_pattern(cx, state);
    let mut unpack = format!("let {pat} := {st}\n");
    let mut extra = String::from("True");
    let (guard, rank, step, tests) = match e {
        FirExpr::While { cond, decreases: Some(rank), .. } if !invariants.is_empty() =>
            (lean_monadic(cx, cond)?, measure(cx, rank)?, lean_monadic(cx, body)?, checks(cx, invariants)?),
        FirExpr::ForRange { var, start, end, .. } => {
            let FirType::Int(w) = var.ty else { return Err(lean_unsupported("non-integer for index")) };
            let i = lean_bind_local(&mut cx.vars, var);
            let (lo, hi) = (lean_expr_arg(cx, start)?, lean_expr_arg(cx, end)?);
            let val = format!("SalRt.val{}", int_tag(w));
            // `SalRt.I128` is a bit vector whose `<` is unsigned: order a signed range by value.
            let (vi, vlo, vhi) = if w == IntWidth::Int128 { (format!("{val} {i}"), format!("{val} {lo}"), format!("{val} {hi}")) }
                else { (i.clone(), lo.clone(), hi.clone()) };
            initial = format!("({lo}, {initial})");
            ty = format!("({} × {ty})", int_lean(w));
            unpack = format!("let {i} := {st}.1\nlet {pat} := {st}.2\n");
            let step = lean_indent(&lean_monadic(cx, body)?, 2);
            let tests = lean_indent(&checks(cx, invariants)?, 2);
            // At exit the for header does not execute. Carry the proved state assertions
            // as a ghost conjunct too, without adding a runtime trap. A clause over the
            // index alone (`i < n`) is false at exit and the range conjuncts subsume it.
            // Guard, tests and ghost branch on one `decide`, and the ghost only speaks at
            // exit: two partly overlapping copies make `simp_all` erase both.
            let held: Vec<FirExpr> = invariants.iter().filter(|c| state.iter().any(|b| mentions(c, b.var))).cloned().collect();
            let ghost = lean_indent(&checks(cx, &held)?, 2);
            let more = format!("_root_.Decidable.decide ({vi} < {vhi})");
            extra = format!("{vlo} ≤ {vi} ∧ ({vi} ≤ {vhi} ∨ {i} = {lo}) ∧ (if {more} then .ok true else {ghost} : Except SalRt.SalFault Bool) = Except.ok true");
            (format!(".ok ({more})"), format!(".ok ({val} {hi} - {val} {i})"),
             if after.is_some() { step } else { format!("SalRt.bind ({step}) fun «$x» => .ok ({i} + 1, «$x»)") },
             format!("if {more} then\n  {tests}\nelse .ok true"))
        }
        _ => return Err(lean_unsupported("while requires both invariant and decreases")),
    };
    // Prove the frame on entry and every back edge; never freeze contents.
    // A modular edit promises only the observable SAL length. Direct
    // stores also preserve the array size before ABI saturation.
    let mut callees = std::collections::BTreeSet::new();
    super::lean_callees(body, &mut callees);
    let edits_slice = callees.iter().filter_map(|name| cx.fir.function(name))
        .any(|f| f.params.iter().any(|p| p.edit && matches!(p.bind.ty, FirType::Slice(_))));
    for (b, x) in state.iter().zip(init) {
        if matches!(b.ty, FirType::Slice(_)) {
            let current = lean_expr_arg(cx, &FirExpr::Var(b.var))?;
            let original = lean_expr_arg(cx, x)?;
            extra = format!("SalRt.sliceLen {current} = SalRt.sliceLen {original} ∧ ({extra})");
            if !edits_slice {
                extra = format!("{current}.size = {original}.size ∧ {extra}");
            }
        }
    }
    let mut term = if after.is_some() {
        format!("SalRt.exitLoop (S := {ty}) (P := {payload})")
    } else {
        format!("«$SalProof».«$vc».loop (S := {ty})")
    };
    for part in [guard, rank, step, tests, extra] {
        let part = lean_indent(&format!("{unpack}{part}"), 4);
        term.push_str(&format!("\n  (fun {st} =>\n    {part})"));
    }
    if let Some((binds, rest)) = after {
        let transition = if matches!(e, FirExpr::ForRange { .. }) {
            "(fun x p => (x.1 + 1, p)) Prod.snd"
        } else {
            "(fun _ p => p) id"
        };
        let pat = lean_bind_pattern(cx, binds);
        let cont = lean_indent(&lean_monadic(cx, rest)?, 4);
        return Ok(format!("{term}\n  {transition} {initial} (fun {pat} =>\n    {cont})"));
    }
    term.push_str(&format!("\n  {initial}"));
    if matches!(e, FirExpr::ForRange { .. }) {
        term = format!("SalRt.bind ({}) fun «$x» => .ok «$x».2", lean_indent(&term, 2));
    }
    Ok(term)
}

/// A chain of (non-pure) `Let` / `Check` continuations, rendered from an explicit frame stack so
/// thousands of sequential statements never grow the Rust stack. A `Let` is `let v : T := e`
/// for a pure value, `SalRt.bind (e : M T) fun v =>` otherwise (an exiting loop ends the chain,
/// see [`annotated_loop`]); a `Check` is an `if` whose `else` faults.
// @sace-calls annotated_loop
// @sace-calls exiting
// @sace-calls lean_let_head
// @sace-calls lean_condition
// @sace-calls lean_fault
// @sace-calls lean_wrap
// @sace-calls lean_is_pure
pub(super) fn lean_spine(cx: &mut LeanExprCx<'_>, e: &FirExpr) -> Result<String, EmitError> {
    let mut frames: Vec<(String, Option<sal_mir::fir::FaultKind>)> = Vec::new();
    let mut cur = e;
    let mut out = loop {
        match cur {
            FirExpr::Let { binds, value, body } if !super::lean_is_pure(cx.fir, cur) => {
                if matches!(**value, FirExpr::ForRange { .. } | FirExpr::While { .. }) && exiting(value) {
                    break annotated_loop(cx, value, Some((binds.as_slice(), &**body)))?;
                }
                if let Some(head) = lean_let_head(cx, binds, value)? {
                    frames.push((head, None));
                }
                cur = &**body;
            }
            FirExpr::Check { cond, fault, then, .. } => {
                let (pre, c) = super::lean_condition(cx, cond)?;
                frames.push((format!("{pre}if {c} then"), Some(*fault)));
                cur = &**then;
            }
            _ => break lean_monadic(cx, cur)?,
        }
    };
    for (head, fault) in frames.into_iter().rev() {
        out = match fault {
            None => format!("{head}\n{out}"),
            Some(f) => format!("{head}\n  {}\nelse .error {}", lean_indent(&super::lean_wrap(&out), 2), super::lean_fault(f)),
        };
    }
    Ok(out)
}

/// The head line of a `Let` binding `value` (`None`: a pure value bound to nothing).
// @sace-calls lean_pure
// @sace-calls lean_arg
fn lean_let_head(cx: &mut LeanExprCx<'_>, binds: &[FirBind], value: &FirExpr) -> Result<Option<String>, EmitError> {
    if super::lean_is_pure(cx.fir, value) {
        if binds.is_empty() {
            return Ok(None);
        }
        let (v, ty) = (super::lean_pure(cx, value)?, lean_binds_type(cx.fir, binds)?);
        let pat = lean_bind_pattern(cx, binds);
        return Ok(Some(if binds.len() == 1 { format!("let {pat} : {ty} := {v}") } else { format!("let {pat} := {v}") }));
    }
    let v = lean_monadic(cx, value)?;
    let value = if binds.is_empty() {
        super::lean_arg(&super::lean_wrap(&v))
    } else {
        format!("({} : {} {})", lean_indent(&v, 1), super::LEAN_M, lean_binds_type(cx.fir, binds)?)
    };
    Ok(Some(format!("SalRt.bind {value} fun {} =>", lean_bind_pattern(cx, binds))))
}

/// Name of the plain-`for` rule in [`FOR_OK_RULES`].
const FOR_OK: &str = "«$SalProof».«$vc».forRange_ok";

/// Rules for plain `for` loops (`SalRt.forRange`): a loop cannot fault when no iteration of its
/// body can, from any state, at any index in range; an in-range `Int64` index converts exactly.
const FOR_OK_RULES: &str = "theorem «$SalProof».«$vc».forRange_ok {σ : Type} (n : Nat) (i : Int) (s : σ) (body : Int → σ → Except SalRt.SalFault σ)
    (h : ∀ j t, i ≤ j → j < i + n → SalRt.exitWP (body j t) (fun _ => True)) :
    SalRt.exitWP (SalRt.forRange n i s body) (fun _ => True) := by
  induction n generalizing i s with
  | zero => simp [SalRt.forRange]
  | succ n ih =>
    have hi := h i s (by omega) (by omega)
    rw [SalRt.forRange]
    cases hb : body i s with
    | error e => rw [hb] at hi; simp at hi
    | ok s' => exact ih (i + 1) s' (fun j t h1 h2 => h j t (by omega) (by omega))

theorem «$SalProof».«$vc».valI64_ofInt (j : Int) (h1 : -9223372036854775808 ≤ j) (h2 : j < 9223372036854775808) :
    SalRt.valI64 (Int64.ofInt j) = j := by
  simp only [SalRt.valI64, Int64.toInt_ofInt]; rw [Int.bmod_eq_of_le] <;> simp only [Int64.size] <;> omega";

/// Reduces `f args ≠ .error e` to `exitWP (f args) (fun _ => True)`, as `sal_nofault` does.
const FOR_OK_NF: &str = "apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (e : SalRt.SalFault), \
    SalRt.exitWP x (fun _ => True) → x ≠ .error e from by intro α x e; cases x <;> simp)";

/// Pushes `exitWP` through binds and branches.
const FOR_OK_SIMP: &str = "simp only [SalRt.exitWP_ok, SalRt.exitWP_error, SalRt.exitWP_bind, SalRt.exitWP_ite, SalRt.bind_ok, \
    SalRt.bind_error, SalRt.bind_ret, ↓reduceIte, ite_true, ite_false, SalRt.ite_prop_both, SalRt.ite_prop_false, \
    SalRt.ite_prop_true_r, SalRt.ite_prop_true_l]";

/// One loop: apply [`FOR_OK`], then normalize the index bounds (a `seqLen` bound to the
/// sequence's length) and the exact `Int64` index.
const FOR_OK_STEP: &str = "(apply «$SalProof».«$vc».forRange_ok; intro «$j» «$t» «$h1» «$h2»; \
    simp only [SalRt.tripCount, SalRt.valI64, SalRt.seqLen_toInt] at «$h1» «$h2»; (try simp at «$h1» «$h2»); \
    (try simp (disch := omega) only [«$SalProof».«$vc».valI64_ofInt]))";

/// Closes a loop-body branch by its `Int64` arithmetic and index checks (a bounded counter).
const FOR_OK_ARITH: &str = "(simp_all [SalRt.indexOk, SalRt.addOkI64, SalRt.subOkI64, SalRt.inRangeI64, SalRt.valI64, \
    Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le] <;> grind)";

/// The `noFault` fallback for plain `for` loops when [`for_ok_rule`] was emitted (else empty):
/// reduce to `exitWP`, apply [`FOR_OK`] at every loop (a second pass reaches loops nested in a
/// loop body), then close each body branch (last: unfold the `Int64` checks for `grind`, which
/// knows the `Int64` range of a loop-carried state).
pub(in crate::emit::lean) fn for_ok_alt(prior: &[String]) -> String {
    if !prior.iter().any(|t| t == FOR_OK) {
        return String::new();
    }
    let rep = format!("repeat' (first | {FOR_OK_STEP} | (intro) | (apply And.intro) | (split) | {FOR_OK_SIMP})");
    format!(" | (solve | ({FOR_OK_NF}; {FOR_OK_SIMP}; {rep}; all_goals (try {rep}); all_goals (first | trivial | (solve | simp_all [SalRt.indexOk]) | omega | {FOR_OK_ARITH})))")
}

/// Emits [`FOR_OK_RULES`] once, before the obligations, when the module has a plain `for` loop
/// and `wanted` (a `noFault` theorem will be emitted: no rule theorems among unproved props).
// @sace-calls lean_rules
pub(in crate::emit::lean) fn for_ok_rule(out: &mut String, emitted: &mut super::super::LeanEmitted, wanted: bool) {
    if wanted && out.contains("SalRt.forRange ") && !emitted.theorems.iter().any(|t| t == FOR_OK) {
        super::super::lean_rules(FOR_OK_RULES, out, emitted);
    }
}
