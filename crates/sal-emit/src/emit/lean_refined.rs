//! Lean 4 (v4.36+) refinement extraction for bounded integer types (`UInt24`, `Int24`, `UInt48`,
//! `Port`, and user-defined `type T = Base where <predicate>`).
//!
//! Translates SAL refinement predicates over `self` into:
//! * Lean 4 `Prop` expressions and named `IsValid` predicate definitions;
//! * Lean 4 decidable `Bool` expressions (`_root_.Decidable.decide (...)`);
//! * Theorem hypothesis binders `(«$href_i» : ...)` and result goals `∀ «$r», ... = .ok «$r» → ...`;
//! * Kernel-checked proof tactics (ZERO `sorry`, ZERO `native_decide`/`bv_decide`, ZERO extra axioms);
//! * Contract injection on [`Module`] so [`super::emit_lean_from_module`] automatically verifies
//!   refined `Item::TypeAlias` parameter assumptions, `edit` post-states, and return obligations.

#![forbid(unsafe_code)]

use super::EmitError;
use sal_core::ast::{BinOp, Expr, Item, Module, Span, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_mir::refined::{canonical_alias_name, collect_refined_alias_specs, lower_refined_spec_module};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

const ZERO_SPAN: Span = Span::new(0, 0);

/// Specification of a refined integer type for Lean 4 extraction.
#[derive(Debug, Clone, PartialEq)]
pub struct LeanRefinedInt {
    pub name: String,
    pub base: IntWidth,
    pub predicate: Expr,
}

impl LeanRefinedInt {
    /// Creates a custom refined integer specification.
    #[must_use]
    pub fn custom(name: impl Into<String>, base: IntWidth, predicate: Expr) -> Self {
        Self { name: name.into(), base, predicate }
    }

    /// Builds a bounded range specification `lo <= self <= hi` (with optional lower bound).
    #[must_use]
    pub fn bounded(name: impl Into<String>, base: IntWidth, lo: Option<i128>, hi: i128) -> Self {
        let mk_lit = |v: i128| {
            if v < 0
                && let Some(pos) = v.checked_neg()
            {
                Expr::Unary { op: UnaryOp::Neg, expr: Box::new(Expr::IntLit(pos, ZERO_SPAN)), span: ZERO_SPAN }
            } else {
                Expr::IntLit(v, ZERO_SPAN)
            }
        };
        let hi_cmp = Expr::Binary {
            op: BinOp::Le,
            lhs: Box::new(Expr::Var("self".to_string(), ZERO_SPAN)),
            rhs: Box::new(mk_lit(hi)),
            span: ZERO_SPAN,
        };
        let pred = match lo {
            Some(min) => Expr::Binary {
                op: BinOp::And,
                lhs: Box::new(Expr::Binary {
                    op: BinOp::Ge,
                    lhs: Box::new(Expr::Var("self".to_string(), ZERO_SPAN)),
                    rhs: Box::new(mk_lit(min)),
                    span: ZERO_SPAN,
                }),
                rhs: Box::new(hi_cmp),
                span: ZERO_SPAN,
            },
            None => hi_cmp,
        };
        Self::custom(name, base, pred)
    }

    /// Standard `UInt24`, `Int24`, `UInt48`, and `Port` refined bounded integer specs.
    #[must_use]
    pub fn std_builtins() -> BTreeMap<String, Self> {
        let mut map = BTreeMap::new();
        for spec in [
            Self::bounded("UInt24", IntWidth::UInt32, None, 0x00FF_FFFF),
            Self::bounded("Int24", IntWidth::Int32, Some(-8_388_608), 8_388_607),
            Self::bounded("UInt48", IntWidth::UInt64, None, 0xFFFF_FFFF_FFFF),
            Self::bounded("Port", IntWidth::UInt16, Some(1), 65_535),
        ] {
            map.insert(spec.name.clone(), spec);
        }
        map
    }
}

fn lean_ref_err(msg: impl Into<String>) -> EmitError {
    EmitError::Unsupported { target: "lean", construct: msg.into() }
}

/// Lean 4 machine-integer type name for `w`.
#[must_use]
pub const fn lean_int_type_name(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::Int16 => "Int16",
        IntWidth::Int32 => "Int32",
        IntWidth::Int64 => "Int64",
        IntWidth::Int128 => "SalRt.I128",
        IntWidth::UInt8 => "UInt8",
        IntWidth::UInt16 => "UInt16",
        IntWidth::UInt32 => "UInt32",
        IntWidth::UInt64 => "UInt64",
        IntWidth::UInt128 => "SalRt.U128",
    }
}

// @sace-calls lean_int_type_name
// @sace-calls lean_ref_err
fn lean_int_lit(v: i128, w: IntWidth) -> Result<String, EmitError> {
    if !w.in_range(v) {
        return Err(lean_ref_err(format!("refinement literal {v} out of range for {}", w.type_name())));
    }
    let ty = lean_int_type_name(w);
    if v < 0 { Ok(format!("((-{}) : {ty})", v.unsigned_abs())) } else { Ok(format!("({v} : {ty})")) }
}

/// Translates a SAL refinement predicate over `self` into a Lean 4 `Prop` expression
/// substituting `self` with `var_name`.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if `predicate` uses an unsupported construct or is not
/// boolean-typed.
// @sace-calls emit_lean_prop_expr
// @sace-calls lean_ref_err
pub fn lean_refined_prop(predicate: &Expr, var_name: &str, base: IntWidth) -> Result<String, EmitError> {
    let (rendered, is_prop) = emit_lean_prop_expr(predicate, var_name, base)?;
    if !is_prop {
        return Err(lean_ref_err("refinement predicate must have Prop/Bool type"));
    }
    Ok(rendered)
}

/// Translates a SAL refinement predicate over `self` into a Lean 4 `Bool` expression.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if `predicate` cannot be translated to a Lean `Prop`.
// @sace-calls lean_refined_prop
pub fn lean_refined_bool_expr(predicate: &Expr, var_name: &str, base: IntWidth) -> Result<String, EmitError> {
    let prop = lean_refined_prop(predicate, var_name, base)?;
    Ok(format!("_root_.Decidable.decide ({prop})"))
}

/// Emits a named Lean 4 `Prop` predicate definition for `spec`:
/// `def «<Name>».IsValid (v : <Base>) : Prop := <prop>`.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if `spec.predicate` cannot be translated.
// @sace-calls lean_int_type_name
// @sace-calls lean_refined_prop
pub fn lean_refined_pred_def(spec: &LeanRefinedInt) -> Result<String, EmitError> {
    let ty = lean_int_type_name(spec.base);
    let prop = lean_refined_prop(&spec.predicate, "v", spec.base)?;
    Ok(format!("def «{}».IsValid (v : {ty}) : Prop :=\n  {prop}\n", spec.name))
}

/// Emits a Lean 4 theorem hypothesis binder for a refined parameter:
/// `(«$href_<hyp_index>» : <prop(param_name)>)`.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if `spec.predicate` cannot be translated.
// @sace-calls lean_refined_prop
pub fn lean_refined_hypothesis(
    spec: &LeanRefinedInt,
    param_name: &str,
    hyp_index: usize,
) -> Result<String, EmitError> {
    let prop = lean_refined_prop(&spec.predicate, param_name, spec.base)?;
    Ok(format!("(«$href_{hyp_index}» : {prop})"))
}

/// Emits a Lean 4 result-refinement goal for a function call returning `Except SalRt.SalFault T`:
/// `∀ «$r», <result_expr> = .ok «$r» → <prop(«$r»)>`.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if `spec.predicate` cannot be translated.
// @sace-calls lean_refined_prop
pub fn lean_refined_result_goal(spec: &LeanRefinedInt, result_expr: &str) -> Result<String, EmitError> {
    let prop = lean_refined_prop(&spec.predicate, "«$r»", spec.base)?;
    Ok(format!("∀ «$r», {result_expr} = .ok «$r» → {prop}"))
}

/// Returns a kernel-checked Lean 4 tactic (zero `sorry`, zero extra axioms) suited to
/// discharging linear arithmetic and bitwise obligations over `base`.
#[must_use]
pub fn lean_refined_proof_tactic(base: IntWidth) -> String {
    let simp_bridge = match base {
        IntWidth::UInt8 => "UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat",
        IntWidth::UInt16 => "UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, UInt16.toNat_ofNat",
        IntWidth::UInt32 => "UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat",
        IntWidth::UInt64 => "UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat",
        IntWidth::Int8 => "Int8.le_iff_toInt_le, Int8.lt_iff_toInt_lt",
        IntWidth::Int16 => "Int16.le_iff_toInt_le, Int16.lt_iff_toInt_lt",
        IntWidth::Int32 => "Int32.le_iff_toInt_le, Int32.lt_iff_toInt_lt",
        IntWidth::Int64 => "Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt",
        IntWidth::Int128 => "SalRt.valI128, SalRt.inRangeI128",
        IntWidth::UInt128 => "SalRt.valU128, SalRt.inRangeU128",
    };
    format!("first | (simp_all [{simp_bridge}] <;> omega) | sal_ok")
}

// @sace-calls lean_int_lit
// @sace-calls emit_lean_prop_bin
// @sace-calls lean_ref_err
fn emit_lean_prop_expr(expr: &Expr, var_name: &str, base: IntWidth) -> Result<(String, bool), EmitError> {
    match expr {
        Expr::Var(name, _) if name == "self" => Ok((var_name.to_string(), false)),
        Expr::BoolLit(b, _) => Ok((if *b { "True" } else { "False" }.to_string(), true)),
        Expr::IntLit(v, _) => Ok((lean_int_lit(*v, base)?, false)),
        Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => {
            if let Expr::IntLit(v, _) = inner.as_ref()
                && let Some(neg) = v.checked_neg()
            {
                return Ok((lean_int_lit(neg, base)?, false));
            }
            let (a, is_prop) = emit_lean_prop_expr(inner, var_name, base)?;
            if is_prop {
                return Err(lean_ref_err("cannot negate Prop in Lean refinement predicate"));
            }
            Ok((format!("(-{a})"), false))
        }
        Expr::Unary { op: UnaryOp::Not, expr: inner, .. } => {
            let (a, is_prop) = emit_lean_prop_expr(inner, var_name, base)?;
            if !is_prop {
                return Err(lean_ref_err("`not` expects Prop in Lean refinement predicate"));
            }
            Ok((format!("(¬({a}))"), true))
        }
        Expr::Unary { op: UnaryOp::BitNot, expr: inner, .. } => {
            let (a, is_prop) = emit_lean_prop_expr(inner, var_name, base)?;
            if is_prop {
                return Err(lean_ref_err("`~` expects integer in Lean refinement predicate"));
            }
            Ok((format!("(~~~{a})"), false))
        }
        Expr::Binary { op, lhs, rhs, .. } => emit_lean_prop_bin(*op, lhs, rhs, var_name, base),
        other => Err(lean_ref_err(format!("unsupported refinement predicate expression in Lean: {other:?}"))),
    }
}

// @sace-calls emit_lean_prop_expr
// @sace-calls lean_ref_err
fn emit_lean_prop_bin(op: BinOp, lhs: &Expr, rhs: &Expr, var_name: &str, base: IntWidth) -> Result<(String, bool), EmitError> {
    let (l, l_prop) = emit_lean_prop_expr(lhs, var_name, base)?;
    let (r, r_prop) = emit_lean_prop_expr(rhs, var_name, base)?;
    match op {
        BinOp::And | BinOp::Or | BinOp::Implies => {
            if !l_prop || !r_prop {
                return Err(lean_ref_err(format!("`{op}` expects Prop operands in Lean refinement")));
            }
            let sym = match op {
                BinOp::And => "∧",
                BinOp::Or => "∨",
                _ => "→",
            };
            Ok((format!("({l} {sym} {r})"), true))
        }
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            if l_prop != r_prop {
                return Err(lean_ref_err("cannot compare Prop with integer in Lean refinement"));
            }
            let sym = match op {
                BinOp::Eq => "=",
                BinOp::Ne => "≠",
                BinOp::Lt => "<",
                BinOp::Le => "≤",
                BinOp::Gt => ">",
                _ => "≥",
            };
            if !l_prop && base == IntWidth::Int128 {
                return Ok((format!("(SalRt.valI128 {l} {sym} SalRt.valI128 {r})"), true));
            }
            Ok((format!("({l} {sym} {r})"), true))
        }
        _ => {
            if l_prop || r_prop {
                return Err(lean_ref_err(format!("operator `{op}` expects integer operands in Lean refinement")));
            }
            if base == IntWidth::Int128 {
                match op {
                    BinOp::Div => return Ok((format!("(BitVec.sdiv {l} {r})"), false)),
                    BinOp::Rem => return Ok((format!("(BitVec.srem {l} {r})"), false)),
                    BinOp::Shr => return Ok((format!("(BitVec.sshiftRight {l} (SalRt.valI128 {r}).toNat)"), false)),
                    _ => {}
                }
            }
            let sym = match op {
                BinOp::Add => "+",
                BinOp::Sub => "-",
                BinOp::Mul => "*",
                BinOp::Div => "/",
                BinOp::Rem => "%",
                BinOp::BitAnd => "&&&",
                BinOp::BitOr => "|||",
                BinOp::BitXor => "^^^",
                BinOp::Shl => "<<<",
                BinOp::Shr => ">>>",
                _ => return Err(lean_ref_err(format!("unsupported Lean refinement operator `{op}`"))),
            };
            Ok((format!("({l} {sym} {r})"), false))
        }
    }
}

/// Resolves every refined `Item::TypeAlias` in `module` (including chained aliases and
/// unrefined aliases of refined aliases) to its base [`IntWidth`] and conjoined predicate,
/// keyed strictly by resolved canonical name.
#[must_use]
pub fn extract_lean_refined_specs(module: &Module) -> BTreeMap<String, LeanRefinedInt> {
    let resolved = sal_core::checker::resolve_module(module);
    collect_refined_alias_specs(&resolved)
        .0
        .into_iter()
        .map(|(name, (base, pred))| (name.clone(), LeanRefinedInt::custom(name, base, pred)))
        .collect()
}

/// Emits Lean 4 `IsValid` `Prop` definitions for every refined `Item::TypeAlias` in `module`.
///
/// # Errors
/// Returns [`EmitError::Unsupported`] if any alias predicate cannot be translated to Lean 4.
// @sace-calls extract_lean_refined_specs
// @sace-calls lean_refined_pred_def
pub fn emit_lean_refined_decls(module: &Module, namespace: &str) -> Result<String, EmitError> {
    let resolved = sal_core::checker::resolve_module(module);
    let specs = extract_lean_refined_specs(&resolved);
    let mut seen = BTreeSet::new();
    let mut body = String::new();
    for item in &resolved.items {
        let Item::TypeAlias(ta) = item else { continue };
        let q = canonical_alias_name(&ta.namespace, &ta.name);
        if !seen.insert(q.clone()) {
            continue;
        }
        if let Some(spec) = specs.get(&q) {
            body.push_str(&lean_refined_pred_def(spec)?);
        }
    }
    if body.is_empty() {
        return Ok(String::new());
    }
    let mut out = String::new();
    let _ = writeln!(out, "\nnamespace {namespace}");
    out.push_str(&body);
    let _ = writeln!(out, "end {namespace}");
    Ok(out)
}

/// Clones `module`, expands every `target(...)` override into a companion verification
/// function sharing the exact contract, resolves namespaces, injects parameter `requires`,
/// `edit`-parameter post-state `ensures`, return `ensures`, and `Option`/`Result` payload
/// contracts for every refined `Item::TypeAlias`, and normalizes refined types to their
/// underlying hardware integer widths for `FIR` / Lean extraction.
#[must_use]
pub fn inject_lean_refined_contracts(module: &Module) -> Module {
    let expanded = sal_core::expand_module_target_overrides_for_spec(module);
    lower_refined_spec_module(&expanded)
}
