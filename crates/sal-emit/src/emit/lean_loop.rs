//! Total loop extraction. The generated rule quantifies over the entire state;
//! only the initial-state premise sees the initializer.

use super::{EmitError, FirBind, FirExpr, FirType, LeanExprCx, int_lean, int_tag, lean_args, lean_bind_local,
    lean_bind_pattern, lean_binds_type, lean_expr_arg, lean_indent, lean_monadic, lean_temp, lean_type_of, lean_unsupported};
use sal_mir::fir::FirPrim;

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

fn checks(cx: &mut LeanExprCx<'_>, invariants: &[FirExpr]) -> Result<String, EmitError> {
    let mut tests = String::from(".ok true");
    for inv in invariants.iter().rev() {
        let clause = lean_indent(&lean_monadic(cx, inv)?, 2);
        tests = format!("«$SalProof».«$vc».both ({clause}) (fun _ =>\n  {})", lean_indent(&tests, 2));
    }
    Ok(tests)
}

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
            initial = format!("({lo}, {initial})");
            ty = format!("({} × {ty})", int_lean(w));
            unpack = format!("let {i} := {st}.1\nlet {pat} := {st}.2\n");
            let step = lean_indent(&lean_monadic(cx, body)?, 2);
            let tests = lean_indent(&checks(cx, invariants)?, 2);
            // At exit the for header does not execute. Carry the proved assertion
            // as a ghost conjunct too, without adding a runtime trap.
            extra = format!("{lo} ≤ {i} ∧ ({i} ≤ {hi} ∨ {i} = {lo}) ∧ ({tests} : Except SalRt.SalFault Bool) = Except.ok true");
            (format!(".ok (_root_.Decidable.decide ({i} < {hi}))"), format!(".ok ({val} {hi} - {val} {i})"),
             if after.is_some() { step } else { format!("SalRt.bind ({step}) fun «$x» => .ok ({i} + 1, «$x»)") },
             format!("if {i} < {hi} then\n  {tests}\nelse .ok true"))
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
