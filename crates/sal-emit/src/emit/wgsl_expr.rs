//! WGSL expressions over `SAL-MIR`. Every checked integer operator, negation, and narrowing
//! cast goes through a `sal_*` helper; `/` on `f32` goes through the fast-math-safe
//! `sal_div_f32`. Operands are sequenced strictly left to right: an operand that a later call
//! could change (or that itself calls) is captured into a `let sal_temp<n>` first, and a `&&` /
//! `||` whose right side calls anything becomes an explicit branch (Naga would otherwise hoist
//! that call above the operator).

use super::wgsl_call::{wgsl_array_get, wgsl_emit_call, wgsl_emit_record, wgsl_float_math, wgsl_pop_count, wgsl_rotate};
use super::wgsl_check::{wgsl_described, wgsl_type_of};
use crate::emit::mir_common::{MirNode, walk_block};
use super::wgsl_edit::WgslWrappers;
use super::wgsl_proofs::{wgsl_arith_proved, wgsl_count, wgsl_unchecked_cast};
use super::wgsl_rt::{WgslHelper, WgslScalar, wgsl_bin_helper, wgsl_cast_helper, wgsl_helper_faults, wgsl_helper_name, wgsl_scalar};
use super::TARGET;
use super::glsl_syntax::{GpuLang, glsl_float_lit, glsl_int_lit};
use crate::emit::{EmitError, unsupported};
use sal_mir::elide::ProvedNodes;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPlace, MirStmt, MirType};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Module-wide emission state.
pub(super) struct WgslModule {
    pub(super) helpers: BTreeSet<WgslHelper>,
    pub(super) wrappers: WgslWrappers,
    /// Some emitted check or helper writes `sal_fault`.
    pub(super) fault: bool,
    /// Functions already emitted whose body may set `sal_fault` (directly or via a callee).
    pub(super) faulting: BTreeSet<String>,
    /// Some `gpuSample*` reads the module-scope `sal_tex` / `sal_samp` bindings.
    pub(super) uses_tex: bool,
    /// The dialect being printed.
    pub(super) lang: GpuLang,
    /// Executable-MIR nodes whose runtime check is certified (`--proofs`; WGSL only).
    pub(super) proved: ProvedNodes,
}

/// Per-function emission state. `setup` holds the statements (operand captures, guarded
/// logical operands) the current statement needs first; `calls` / `user_calls` count helper
/// and user calls emitted so far, for operand sequencing.
pub(super) struct WgslFn<'m, 's> {
    pub(super) mir: &'m MirModule,
    pub(super) func: &'m MirFunction,
    pub(super) module: &'s mut WgslModule,
    /// Type of every `SAL-MIR` local (parameters, `let`s, `for` variables).
    pub(super) locals: BTreeMap<&'m str, &'m MirType>,
    /// `edit` parameters, passed as `ptr<function, T>`.
    pub(super) ptr_params: BTreeSet<&'m str>,
    /// Locals written after their declaration (assigned, `arraySet`, or passed `edit`): `var`.
    pub(super) vars: BTreeSet<&'m str>,
    names: BTreeMap<String, String>,
    pub(super) setup: String,
    pub(super) calls: usize,
    pub(super) user_calls: usize,
    /// Calls to `faulting` functions emitted so far (each statement polls `sal_fault` after one).
    pub(super) fault_calls: usize,
    /// This function's body may set `sal_fault` (a check, a checked helper, or a faulting call).
    pub(super) may_fault: bool,
    next_temp: usize,
}

/// Fresh per-function state for `func`.
// @sace-calls walk_block
pub(super) fn wgsl_start_function<'m, 's>(mir: &'m MirModule, func: &'m MirFunction, module: &'s mut WgslModule) -> WgslFn<'m, 's> {
    let mut locals: BTreeMap<&str, &MirType> = func.params.iter().map(|p| (p.name.as_str(), &p.ty)).collect();
    let mut vars = BTreeSet::new();
    walk_block(&func.body, &mut |node| match node {
        MirNode::Stmt(MirStmt::Let { name, ty, .. } | MirStmt::ForRange { var: name, ty, .. }) => {
            locals.insert(name.as_str(), ty);
        }
        MirNode::Stmt(MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. }) => {
            vars.insert(place.local.as_str());
        }
        MirNode::Expr(MirExpr { kind: MirExprKind::Call { args, .. }, .. }) => {
            vars.extend(args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.as_str()) } else { None }));
        }
        _ => {}
    });
    // GLSL `inout` parameters are plain lvalues: only WGSL passes `edit` places by pointer.
    let wgsl = module.lang == GpuLang::Wgsl;
    let ptr_params = func.params.iter().filter(|p| wgsl && p.mode == ParamMode::Edit).map(|p| p.name.as_str()).collect();
    WgslFn { mir, func, module, locals, ptr_params, vars, names: BTreeMap::new(), setup: String::new(), calls: 0, user_calls: 0, fault_calls: 0, may_fault: false, next_temp: 0 }
}

/// The next unused `sal_temp<n>` of this function.
// @sace-calls available_name
pub(super) fn wgsl_new_temp(f: &mut WgslFn<'_, '_>) -> String {
    let stem = format!("sal_temp{}", f.next_temp);
    f.next_temp += 1;
    f.module.wrappers.available_name(&stem)
}

/// WGSL name of local `name` (a `$` temporary takes the next `sal_temp<n>` on first use).
// @sace-calls local_name
// @sace-calls wgsl_new_temp
pub(super) fn wgsl_local(f: &mut WgslFn<'_, '_>, name: &str) -> String {
    if let Some(n) = f.names.get(name) {
        return n.clone();
    }
    let n = f.module.lang.local_name(name).unwrap_or_else(|| wgsl_new_temp(f));
    f.names.insert(name.to_string(), n.clone());
    n
}

/// `x`, `(*p)` for an `edit` parameter, then `.field`s.
// @sace-calls wgsl_local
// @sace-calls ident
pub(super) fn wgsl_place_ref(f: &mut WgslFn<'_, '_>, place: &MirPlace) -> String {
    let name = wgsl_local(f, &place.local);
    let mut out = if f.ptr_params.contains(place.local.as_str()) { format!("(*{name})") } else { name };
    let lang = f.module.lang;
    place.fields.iter().for_each(|field| out.push_str(&format!(".{}", lang.ident(field))));
    out
}

/// Writes the pending setup statements at `pad`.
pub(super) fn wgsl_flush(f: &mut WgslFn<'_, '_>, out: &mut String, pad: &str) {
    for line in f.setup.lines() {
        let _ = writeln!(out, "{pad}{line}");
    }
    f.setup.clear();
}

/// `helper(args)`, registering the helper.
// @sace-calls wgsl_helper_name
// @sace-calls wgsl_helper_faults
pub(super) fn wgsl_use_helper(f: &mut WgslFn<'_, '_>, helper: WgslHelper, args: &str) -> String {
    f.module.helpers.insert(helper);
    f.may_fault |= wgsl_helper_faults(helper);
    f.calls += 1;
    format!("{}({args})", wgsl_helper_name(helper))
}

/// One emitted operand: its type, the setup length right after it, and what it contained.
pub(super) struct WgslSeqOperand {
    pub(super) ty: Option<MirType>,
    pub(super) pos: usize,
    pub(super) had_call: bool,
    pub(super) had_user_call: bool,
    pub(super) is_literal: bool,
    pub(super) is_edit: bool,
}

/// Captures `value` into a `let sal_temp<n>` (GLSL: `T sal_temp<n>`) inserted at setup offset
/// `position`.
// @sace-calls wgsl_new_temp
// @sace-calls wgsl_type_of
// @sace-calls decl
pub(super) fn wgsl_capture(f: &mut WgslFn<'_, '_>, value: &mut String, ty: Option<&MirType>, position: usize) -> Result<(), EmitError> {
    let temp = wgsl_new_temp(f);
    let line = match (f.module.lang, ty) {
        (GpuLang::Glsl, Some(ty)) => format!("{} = {value};\n", GpuLang::Glsl.decl(false, &temp, ty)?),
        (GpuLang::Glsl, None) => return Err(unsupported(TARGET, "untyped GLSL temporary")),
        (GpuLang::Wgsl, _) => {
            let annotation = ty.map(wgsl_type_of).transpose()?.map_or_else(String::new, |t| format!(": {t}"));
            format!("let {temp}{annotation} = {value};\n")
        }
    };
    f.setup.insert_str(position, &line);
    *value = temp;
    Ok(())
}

/// Hoists every earlier operand a later one could reorder: one emitted before later setup,
/// a call before a later call, a user call before a later read, or a read before a later user
/// call (which may write it through `edit`).
// @sace-calls wgsl_capture
pub(super) fn wgsl_sequence(f: &mut WgslFn<'_, '_>, values: &mut [String], ops: &[WgslSeqOperand]) -> Result<(), EmitError> {
    let (end, Some(last)) = (f.setup.len(), ops.last()) else { return Ok(()) };
    let (mut later_call, mut later_user_call) = (last.had_call, last.had_user_call);
    let mut later_non_lit = !last.is_literal && !last.is_edit;
    for (i, op) in ops.iter().enumerate().rev().skip(1) {
        let hoist = !op.is_edit
            && ((op.pos < end && !op.is_literal) || (op.had_call && later_call) || (op.had_user_call && later_non_lit) || (!op.is_literal && later_user_call));
        if hoist && let Some(value) = values.get_mut(i) {
            wgsl_capture(f, value, op.ty.as_ref(), op.pos)?;
        }
        later_call |= op.had_call;
        later_user_call |= op.had_user_call;
        later_non_lit |= !op.is_literal && !op.is_edit;
    }
    Ok(())
}

pub(super) fn wgsl_is_literal(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero)
}

/// Emits `items` left to right, then sequences them.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_is_literal
// @sace-calls wgsl_sequence
pub(super) fn wgsl_emit_operands(f: &mut WgslFn<'_, '_>, items: &[&MirExpr]) -> Result<Vec<String>, EmitError> {
    let (mut values, mut ops) = (Vec::with_capacity(items.len()), Vec::with_capacity(items.len()));
    for e in items {
        let (calls, user_calls) = (f.calls, f.user_calls);
        values.push(wgsl_emit_expr(f, e)?);
        ops.push(WgslSeqOperand { ty: Some(e.ty.clone()), pos: f.setup.len(), had_call: f.calls > calls, had_user_call: f.user_calls > user_calls, is_literal: wgsl_is_literal(e), is_edit: false });
    }
    wgsl_sequence(f, &mut values, &ops)?;
    Ok(values)
}

/// `0i` / `0u` / `0.0` / `false` / `T()`: the value a faulting function returns.
// @sace-calls wgsl_type_of
pub(super) fn wgsl_zero_of(ty: &MirType) -> Result<String, EmitError> {
    match ty {
        MirType::Int(IntWidth::Int32) => Ok("0i".into()),
        MirType::Int(IntWidth::UInt32) => Ok("0u".into()),
        MirType::Float32 => Ok("0.0".into()),
        MirType::Bool => Ok("false".into()),
        other => Ok(format!("{}()", wgsl_type_of(other)?)),
    }
}

/// An `i32` literal bare, a `u32` literal with its explicit `u` suffix.
// @sace-calls wgsl_described
fn wgsl_int_lit(n: i128, ty: &MirType) -> Result<String, EmitError> {
    match ty {
        MirType::Int(IntWidth::Int32) if IntWidth::Int32.in_range(n) => Ok(n.to_string()),
        MirType::Int(IntWidth::UInt32) if IntWidth::UInt32.in_range(n) => Ok(format!("{n}u")),
        other => Err(unsupported(TARGET, format!("integer literal `{n}` of {} (WGSL integers are 32-bit)", wgsl_described(other)))),
    }
}

/// A finite `f32` literal (always with a `.`); NaN / infinities as exact `bitcast<f32>` bits.
#[allow(clippy::cast_possible_truncation)] // `SAL-MIR` already rounded `Float32` literals to f32.
fn wgsl_float_lit(v: f64) -> String {
    let x = v as f32;
    if x.is_nan() {
        return "bitcast<f32>(0x7fc00000u)".into();
    }
    if x.is_infinite() {
        return if x.is_sign_positive() { "bitcast<f32>(0x7f800000u)" } else { "bitcast<f32>(0xff800000u)" }.into();
    }
    let text = x.to_string();
    if text.contains('.') { text } else { format!("{text}.0") }
}

/// WGSL operator of a binary `op`.
fn wgsl_op_symbol(op: BinOp) -> Result<&'static str, EmitError> {
    Ok(match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        #[allow(unreachable_patterns)]
        other => return Err(unsupported(TARGET, format!("operator `{other:?}`"))),
    })
}

/// `&&` / `||`; a right side that calls anything runs inside an explicit branch.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_new_temp
// @sace-calls decl
fn wgsl_logical(f: &mut WgslFn<'_, '_>, and: bool, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
    let left = wgsl_emit_expr(f, lhs)?;
    let (rhs_start, calls_before_rhs) = (f.setup.len(), f.calls);
    let right = wgsl_emit_expr(f, rhs)?;
    if f.calls == calls_before_rhs && f.setup.len() == rhs_start {
        return Ok(format!("({left} {} {right})", if and { "&&" } else { "||" }));
    }
    let rhs_setup = f.setup.split_off(rhs_start);
    let result = wgsl_new_temp(f);
    let guard = if and { result.clone() } else { format!("!{result}") };
    let head = f.module.lang.decl(true, &result, &MirType::Bool)?;
    let _ = writeln!(f.setup, "{head} = {left};\nif ({guard}) {{");
    for line in rhs_setup.lines() {
        let _ = writeln!(f.setup, "    {line}");
    }
    let _ = writeln!(f.setup, "    {result} = {right};\n}}");
    Ok(result)
}

/// Bitwise, shift (count checked to `0..32`), checked arithmetic, and comparison operators of
/// node `e`; a certified check prints the plain WGSL operator.
// @sace-calls wgsl_emit_operands
// @sace-calls wgsl_capture
// @sace-calls wgsl_op_symbol
// @sace-calls wgsl_use_helper
// @sace-calls wgsl_bin_helper
// @sace-calls wgsl_scalar
// @sace-calls wgsl_count
// @sace-calls wgsl_arith_proved
// @sace-calls proved
fn wgsl_binary(f: &mut WgslFn<'_, '_>, e: &MirExpr, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
    let [mut l, r] = <[String; 2]>::try_from(wgsl_emit_operands(f, &[lhs, rhs])?).map_err(|_| unsupported(TARGET, "binary operands"))?;
    let sym = wgsl_op_symbol(op)?;
    if matches!(op, BinOp::Shl | BinOp::Shr) {
        let proved = f.proved(e, SiteKind::ShiftCount);
        if op == BinOp::Shl && proved && !matches!(lhs.kind, MirExprKind::Local(_)) {
            // WGSL 1.0 §8.5.1 rejects const-eval `<<` that shifts out bits or flips sign;
            // binding a non-local `lhs` to a typed `let` forces runtime evaluation.
            let pos = f.setup.len();
            wgsl_capture(f, &mut l, Some(&lhs.ty), pos)?;
        }
        let count = wgsl_count(f, &rhs.ty, &r, proved);
        return Ok(format!("({l} {sym} {count})"));
    }
    if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) {
        let scalar = wgsl_scalar(&lhs.ty).ok_or_else(|| unsupported(TARGET, format!("`{sym}` on {}", wgsl_described(&lhs.ty))))?;
        if let Some(helper) = wgsl_bin_helper(scalar, op).filter(|_| !wgsl_arith_proved(f, e, op, scalar)) {
            return Ok(wgsl_use_helper(f, helper, &format!("{l}, {r}")));
        }
    }
    Ok(format!("({l} {sym} {r})"))
}

/// Checked `i32` negation (plain when node `e`'s check is certified), `f32` negation, `!`, and `~`.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_use_helper
// @sace-calls wgsl_scalar
// @sace-calls proved
fn wgsl_unary(f: &mut WgslFn<'_, '_>, e: &MirExpr, op: UnaryOp, operand: &MirExpr) -> Result<String, EmitError> {
    let (inner, ty) = (wgsl_emit_expr(f, operand)?, &e.ty);
    match (op, wgsl_scalar(ty)) {
        (UnaryOp::Neg, Some(WgslScalar::I32)) if !f.proved(e, SiteKind::NegOverflow) => Ok(wgsl_use_helper(f, WgslHelper::NegI32, &inner)),
        (UnaryOp::Neg, Some(WgslScalar::I32 | WgslScalar::F32)) => Ok(format!("-({inner})")),
        (UnaryOp::Not, _) if operand.ty == MirType::Bool => Ok(format!("!({inner})")),
        (UnaryOp::BitNot, Some(WgslScalar::I32 | WgslScalar::U32)) => Ok(format!("(~{inner})")),
        _ => Err(unsupported(TARGET, format!("unary `{op:?}` on {}", wgsl_described(ty)))),
    }
}

/// Checked numeric conversions of node `e` through `sal_*` helpers (a plain conversion when
/// certified); `bool` <-> integer as WGSL `T(x)`.
// @sace-calls wgsl_emit_expr
// @sace-calls wgsl_use_helper
// @sace-calls wgsl_cast_helper
// @sace-calls wgsl_scalar
// @sace-calls ty
// @sace-calls proved
// @sace-calls wgsl_unchecked_cast
fn wgsl_cast(f: &mut WgslFn<'_, '_>, e: &MirExpr, inner: &MirExpr) -> Result<String, EmitError> {
    let (value, dst) = (wgsl_emit_expr(f, inner)?, &e.ty);
    let proved = f.proved(e, SiteKind::CastOverflow);
    match (wgsl_scalar(&inner.ty), wgsl_scalar(dst)) {
        (Some(src), Some(to)) => Ok(match wgsl_cast_helper(src, to) {
            Some(helper) => match wgsl_unchecked_cast(helper, &value).filter(|_| proved) {
                Some(plain) => plain,
                None => wgsl_use_helper(f, helper, &value),
            },
            None => format!("{}({value})", f.module.lang.ty(dst)?),
        }),
        (None, Some(WgslScalar::I32 | WgslScalar::U32)) if inner.ty == MirType::Bool => Ok(format!("{}({value})", f.module.lang.ty(dst)?)),
        (Some(WgslScalar::I32 | WgslScalar::U32), None) if *dst == MirType::Bool => Ok(format!("bool({value})")),
        _ => Err(unsupported(TARGET, format!("cast from {} to {}", wgsl_described(&inner.ty), wgsl_described(dst)))),
    }
}

// @sace-calls ident
// @sace-calls ty
/// WGSL text of `e`; its setup statements are appended to `f.setup`.
// @sace-calls wgsl_int_lit
// @sace-calls wgsl_float_lit
// @sace-calls wgsl_zero_of
// @sace-calls wgsl_place_ref
// @sace-calls wgsl_unary
// @sace-calls wgsl_logical
// @sace-calls wgsl_binary
// @sace-calls wgsl_cast
// @sace-calls wgsl_emit_call
// @sace-calls wgsl_emit_record
// @sace-calls wgsl_emit_operands
// @sace-calls wgsl_array_get
// @sace-calls wgsl_rotate
// @sace-calls wgsl_pop_count
// @sace-calls wgsl_float_math
// @sace-calls glsl_int_lit
// @sace-calls glsl_float_lit
// @sace-calls zero
// @sace-calls proved
pub(super) fn wgsl_emit_expr(f: &mut WgslFn<'_, '_>, e: &MirExpr) -> Result<String, EmitError> {
    let glsl = f.module.lang == GpuLang::Glsl;
    match &e.kind {
        MirExprKind::Int(n) if glsl => glsl_int_lit(*n, &e.ty).ok_or_else(|| unsupported(TARGET, format!("integer literal `{n}` outside 32 bits"))),
        MirExprKind::Int(n) => wgsl_int_lit(*n, &e.ty),
        MirExprKind::Float(v) if e.ty == MirType::Float32 => Ok(if glsl { glsl_float_lit(*v) } else { wgsl_float_lit(*v) }),
        MirExprKind::Bool(b) => Ok(b.to_string()),
        MirExprKind::Zero => f.module.lang.zero(f.mir, &e.ty),
        MirExprKind::Local(name) => Ok(wgsl_place_ref(f, &MirPlace { local: name.clone(), fields: Vec::new(), ty: e.ty.clone() })),
        MirExprKind::Field { base, field } => Ok(format!("{}.{}", wgsl_emit_expr(f, base)?, f.module.lang.ident(field))),
        MirExprKind::Unary { op, operand } => wgsl_unary(f, e, *op, operand),
        MirExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => wgsl_logical(f, *op == BinOp::And, lhs, rhs),
        MirExprKind::Binary { op, lhs, rhs } => wgsl_binary(f, e, *op, lhs, rhs),
        MirExprKind::Cast(inner) => wgsl_cast(f, e, inner),
        MirExprKind::Call { callee, args } => wgsl_emit_call(f, callee, args),
        MirExprKind::Record { name, fields } => wgsl_emit_record(f, name, fields),
        MirExprKind::ArrayLit(items) => {
            let values = wgsl_emit_operands(f, &items.iter().collect::<Vec<_>>())?;
            Ok(format!("{}({})", f.module.lang.ty(&e.ty)?, values.join(", ")))
        }
        MirExprKind::ArrayGet { array, index } => {
            let proved = f.proved(e, SiteKind::ArrayBounds);
            wgsl_array_get(f, array, index, proved)
        }
        MirExprKind::Rotate { left, value, count } => {
            let proved = f.proved(e, SiteKind::RotateCount);
            wgsl_rotate(f, *left, value, count, proved)
        }
        MirExprKind::Wrapping { op, lhs, rhs } if matches!(e.ty, MirType::Int(IntWidth::Int32 | IntWidth::UInt32)) => {
            use sal_mir::mir::WrapOp;
            let [l, r] = <[String; 2]>::try_from(wgsl_emit_operands(f, &[lhs, rhs])?).map_err(|_| unsupported(TARGET, "wrapping operands"))?;
            let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
            Ok(format!("({l} {sym} {r})"))
        }
        MirExprKind::BitCount(..) if glsl => Err(unsupported(TARGET, "bit counts (GLSL ES 3.00 has no `bitCount`)")),
        MirExprKind::BitCount(kind, value) if e.ty != MirType::Int(IntWidth::Int64) => wgsl_pop_count(f, *kind, value),
        MirExprKind::FloatMath { op, args } => wgsl_float_math(f, *op, args, &e.ty),
        _ => Err(unsupported(TARGET, format!("expression of {} outside the WGSL subset", wgsl_described(&e.ty)))),
    }
}
