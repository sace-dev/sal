//! `SAL-MIR` expressions -> Structured Text. Every trapping operation is a helper `FUNCTION`
//! call hoisted into a `SAL_TEMP_<n>` and followed by the `SAL_FAULT` guard; an operand whose
//! value a later operand's hoisted setup could change is captured at its evaluation point.

#![forbid(unsafe_code)]

use super::st_checked::{
    ST_FAULT_ARGS, ST_FAULT_GUARD, StGlobals, StHelper, StModuleTracker, TARGET, st_helper_name,
    st_ident, st_int_width, st_min_lit, st_return_type, st_type,
};
use crate::emit::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirPlace, MirType};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// `true` if `e` contains a `/` or `MOD`.
fn st_divides(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Binary { op: BinOp::Div | BinOp::Rem, .. } => true,
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => st_divides(a) || st_divides(b),
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) => st_divides(x),
        MirExprKind::Call { args, .. } => args.iter().any(|a| matches!(a, MirArg::Value(v) if st_divides(v))),
        MirExprKind::ArrayLit(items) | MirExprKind::Runtime { args: items, .. } => items.iter().any(st_divides),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().any(|(_, v)| st_divides(v)),
        _ => false,
    }
}

/// Per-`FUNCTION` emission state.
pub struct StFn<'m> {
    pub mir: &'m MirModule,
    pub globals: &'m StGlobals,
    pub trk: &'m mut StModuleTracker,
    /// `SAL-MIR` local -> ST variable.
    pub names: BTreeMap<String, String>,
    /// ST types of `SAL_TEMP_0..`.
    pub temps: Vec<String>,
    /// The `FUNCTION`'s own result variable.
    pub fn_var: String,
    pub unit_ret: bool,
}

/// `n` as an ST integer literal (`LINT` minimum spelled without overflowing the literal).
// @sace-calls st_min_lit
pub fn st_int_lit(n: i128) -> Result<String, EmitError> {
    if n == i128::from(i64::MIN) {
        Ok(st_min_lit(IntWidth::Int64))
    } else if (i128::from(i64::MIN)..=i128::from(u64::MAX)).contains(&n) {
        Ok(n.to_string())
    } else {
        Err(unsupported(TARGET, format!("integer literal `{n}` out of 64-bit range")))
    }
}

/// `v` as an ST real literal (always with a `.`; exponent as `E`).
fn st_float_lit(v: f64, is_f32: bool) -> Result<String, EmitError> {
    if !v.is_finite() {
        return Err(unsupported(TARGET, "non-finite float literal"));
    }
    #[allow(clippy::cast_possible_truncation)] // A `Float32` literal is an exact f32 value.
    let text = if is_f32 { format!("{:?}", v as f32) } else { format!("{v:?}") };
    let (mant, exp) = text.split_once('e').map_or((text.as_str(), None), |(m, e)| (m, Some(e)));
    let mant = if mant.contains('.') { mant.to_string() } else { format!("{mant}.0") };
    Ok(exp.map_or_else(|| mant.clone(), |e| format!("{mant}E{e}")))
}

/// `true` when `value` can never change after it was rendered (literal or fresh temp).
fn st_stable(value: &str) -> bool {
    let temp = value.strip_prefix("SAL_TEMP_").is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    temp || matches!(value, "TRUE" | "FALSE") || value.trim_start_matches('-').bytes().all(|b| b.is_ascii_digit() || b == b'.' || b == b'E')
}

impl StFn<'_> {
    pub fn temp(&mut self, ty: &str) -> String {
        let name = format!("SAL_TEMP_{}", self.temps.len());
        self.temps.push(ty.to_string());
        name
    }

    // @sace-calls st_type
    pub fn st_ty(&self, ty: &MirType) -> Result<String, EmitError> {
        st_type(ty, self.globals)
    }

    pub fn local(&self, name: &str) -> Result<String, EmitError> {
        self.names.get(name).cloned().ok_or_else(|| unsupported(TARGET, format!("unknown local `{name}`")))
    }

    // @sace-calls local
    pub fn place(&self, p: &MirPlace) -> Result<String, EmitError> {
        let mut path = self.local(&p.local)?;
        for field in &p.fields {
            let _ = write!(path, ".{}", st_ident(field));
        }
        Ok(path)
    }

    /// A later operand's setup (inserted after `position`) may change the place `value` reads:
    /// snapshot it into a temp at its original evaluation point.
    // @sace-calls temp
    // @sace-calls st_ty
    // @sace-calls st_stable
    pub fn capture(&mut self, out: &mut String, ind: usize, value: String, ty: &MirType, position: usize) -> Result<String, EmitError> {
        if position == out.len() || st_stable(&value) {
            return Ok(value);
        }
        let temp = self.temp(&self.st_ty(ty)?);
        out.insert_str(position, &format!("{}{temp} := {value};\n", " ".repeat(ind)));
        Ok(temp)
    }

    /// Renders `items` left to right, capturing earlier values a later operand's setup could change.
    // @sace-calls expr
    // @sace-calls capture
    pub fn operands(&mut self, out: &mut String, ind: usize, items: &[&MirExpr]) -> Result<Vec<String>, EmitError> {
        let mut values = Vec::with_capacity(items.len());
        for &item in items {
            let value = self.expr(out, ind, item)?;
            values.push((value, &item.ty, out.len()));
        }
        let mut rendered = Vec::with_capacity(values.len());
        for (value, ty, position) in values.into_iter().rev() {
            rendered.push(self.capture(out, ind, value, ty, position)?);
        }
        rendered.reverse();
        Ok(rendered)
    }

    /// `SAL_TEMP_n := name(args);` followed by the fault guard; evaluates to the temp.
    pub fn call(&mut self, out: &mut String, ind: usize, name: &str, args: &str, ty: &str) -> String {
        let result = self.temp(ty);
        let pad = " ".repeat(ind);
        let _ = writeln!(out, "{pad}{result} := {name}({args});\n{pad}{ST_FAULT_GUARD}");
        result
    }

    // @sace-calls st_helper_name
    fn checked(&mut self, out: &mut String, ind: usize, helper: StHelper, args: &str, w: IntWidth) -> String {
        self.trk.helpers.insert(helper);
        self.call(out, ind, &st_helper_name(helper), &format!("{args}, {ST_FAULT_ARGS}"), st_int_width(w))
    }

    // @sace-calls checked
    fn cast(&mut self, out: &mut String, ind: usize, inner: &MirExpr, dst: &MirType) -> Result<String, EmitError> {
        let v = self.expr(out, ind, inner)?;
        let real = |is_f32: bool| if is_f32 { "REAL" } else { "LREAL" };
        Ok(match (&inner.ty, dst) {
            (src, dst) if src == dst => v,
            (MirType::Int(s), MirType::Int(d)) if IntWidth::can_widen(*s, *d) => format!("{}_TO_{}({v})", st_int_width(*s), st_int_width(*d)),
            (MirType::Int(s), MirType::Int(d)) => self.checked(out, ind, StHelper::IntCast(*s, *d), &v, *d),
            (MirType::Float32, MirType::Float64) => format!("REAL_TO_LREAL({v})"),
            (MirType::Float64, MirType::Float32) => format!("LREAL_TO_REAL({v})"),
            (MirType::Int(s), MirType::Float32 | MirType::Float64) => format!("{}_TO_{}({v})", st_int_width(*s), real(*dst == MirType::Float32)),
            (MirType::Bool, MirType::Int(d)) => format!("BOOL_TO_{}({v})", st_int_width(*d)),
            (MirType::Int(_), MirType::Bool) => format!("({v} <> 0)"),
            (MirType::Float32 | MirType::Float64, MirType::Int(d)) => {
                let helper = StHelper::FloatToInt { is_f32: inner.ty == MirType::Float32, dst: *d };
                self.checked(out, ind, helper, &v, *d)
            }
            (src, dst) => return Err(unsupported(TARGET, format!("cast from `{src:?}` to `{dst:?}`"))),
        })
    }

    /// `and` / `or`: a right operand with hoisted setup, or one that divides (a PLC may fault on
    /// a `REAL` division by zero), runs only when it decides the result (ST `AND` / `OR` are
    /// not guaranteed to short-circuit).
    // @sace-calls st_divides
    fn logical(&mut self, out: &mut String, ind: usize, and: bool, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
        let l = self.expr(out, ind, lhs)?;
        let start = out.len();
        let r = self.expr(out, ind, rhs)?;
        let kw = if and { "AND" } else { "OR" };
        if start == out.len() && !st_divides(rhs) {
            return Ok(format!("({l} {kw} {r})"));
        }
        let setup = out.split_off(start);
        let result = self.temp("BOOL");
        let pad = " ".repeat(ind);
        let cond = if and { result.clone() } else { format!("NOT {result}") };
        let _ = writeln!(out, "{pad}{result} := {l};\n{pad}IF {cond} THEN");
        for line in setup.lines() {
            let _ = writeln!(out, "    {line}");
        }
        let _ = writeln!(out, "{pad}    {result} := {r};\n{pad}END_IF;");
        Ok(result)
    }

    // @sace-calls checked
    // @sace-calls operands
    fn binary(&mut self, out: &mut String, ind: usize, op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Result<String, EmitError> {
        let [l, r] = <[String; 2]>::try_from(self.operands(out, ind, &[lhs, rhs])?).map_err(|_| unsupported(TARGET, "binary operands"))?;
        if let MirType::Int(w) = lhs.ty {
            let helper = match op {
                BinOp::Add => Some(StHelper::Add(w)),
                BinOp::Sub => Some(StHelper::Sub(w)),
                BinOp::Mul => Some(StHelper::Mul(w)),
                BinOp::Div => Some(StHelper::Div(w)),
                BinOp::Rem => Some(StHelper::Mod(w)),
                _ => None,
            };
            if let Some(helper) = helper {
                return Ok(self.checked(out, ind, helper, &format!("{l}, {r}"), w));
            }
        }
        if matches!(lhs.ty, MirType::Record(_) | MirType::Array(..)) {
            return Err(unsupported(TARGET, format!("operator `{op}` on aggregate `{:?}`", lhs.ty)));
        }
        let op_s = match op {
            BinOp::Eq => "=",
            BinOp::Ne => "<>",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "MOD",
            _ => return Err(unsupported(TARGET, format!("operator `{op}` on `{:?}`", lhs.ty))),
        };
        Ok(format!("({l} {op_s} {r})"))
    }

    /// A user `FUNCTION` call: inputs, then `edit` places (`VAR_IN_OUT`), then the fault pair.
    // @sace-calls call
    // @sace-calls place
    // @sace-calls capture
    // @sace-calls st_return_type
    // @sace-calls fn_name
    fn user_call(&mut self, out: &mut String, ind: usize, callee: &str, args: &[MirArg], ret: &MirType) -> Result<String, EmitError> {
        let mir = self.mir;
        let f = mir.functions.iter().find(|f| f.name == callee).ok_or_else(|| unsupported(TARGET, format!("call to `{callee}`")))?;
        if f.params.len() != args.len() {
            return Err(unsupported(TARGET, format!("call to `{callee}` with {} arguments", args.len())));
        }
        let (mut inputs, mut edits) = (Vec::new(), Vec::new());
        for (param, arg) in f.params.iter().zip(args) {
            match (param.mode == ParamMode::Edit, arg) {
                (true, MirArg::Place(p)) => edits.push(self.place(p)?),
                (true, MirArg::Value(v)) => {
                    let value = self.expr(out, ind, v)?;
                    let temp = self.temp(&self.st_ty(&v.ty)?);
                    let _ = writeln!(out, "{}{temp} := {value};", " ".repeat(ind));
                    edits.push(temp);
                }
                (false, MirArg::Place(p)) => inputs.push((self.place(p)?, &p.ty, out.len())),
                (false, MirArg::Value(v)) => inputs.push((self.expr(out, ind, v)?, &v.ty, out.len())),
            }
        }
        let mut rendered = Vec::with_capacity(inputs.len() + edits.len() + 1);
        for (value, ty, position) in inputs.into_iter().rev() {
            rendered.push(self.capture(out, ind, value, ty, position)?);
        }
        rendered.reverse();
        rendered.extend(edits);
        rendered.push(ST_FAULT_ARGS.to_string());
        let ret_ty = st_return_type(ret, self.globals)?;
        let name = self.globals.fn_name(callee)?.to_string();
        Ok(self.call(out, ind, &name, &rendered.join(", "), &ret_ty))
    }

    /// The ST enumerator of `choice`'s variant `tag`.
    // @sace-calls st_ident
    pub fn variant(&self, choice: &str, tag: i64) -> Result<String, EmitError> {
        let c = self.mir.choices.get(choice).ok_or_else(|| unsupported(TARGET, format!("choice `{choice}`")))?;
        let v = c.variants.iter().find(|v| v.tag == tag).ok_or_else(|| unsupported(TARGET, format!("variant {tag} of `{choice}`")))?;
        Ok(st_ident(&v.name))
    }

    /// All-zero bits of `ty`; an aggregate is a fresh (zero-initialised, never written) temp.
    // @sace-calls variant
    fn zero(&mut self, ty: &MirType) -> Result<String, EmitError> {
        Ok(match ty {
            MirType::Int(_) => "0".to_string(),
            MirType::Float32 | MirType::Float64 => "0.0".to_string(),
            MirType::Bool | MirType::Unit => "FALSE".to_string(),
            MirType::Choice(c) => self.variant(c, 0)?,
            other => self.temp(&self.st_ty(other)?),
        })
    }

    // @sace-calls st_int_lit
    // @sace-calls st_float_lit
    // @sace-calls cast
    // @sace-calls logical
    // @sace-calls binary
    // @sace-calls user_call
    // @sace-calls zero
    // @sace-calls checked
    // @sace-calls bitwise
    // @sace-calls bit_not
    // @sace-calls rotate
    // @sace-calls st_pop_count
    // @sace-calls array_get
    // @sace-calls aggregate_temp
    pub fn expr(&mut self, out: &mut String, ind: usize, e: &MirExpr) -> Result<String, EmitError> {
        match &e.kind {
            MirExprKind::Int(n) => st_int_lit(*n),
            MirExprKind::Float(v) => st_float_lit(*v, e.ty == MirType::Float32),
            MirExprKind::Bool(b) => Ok(if *b { "TRUE" } else { "FALSE" }.to_string()),
            MirExprKind::Zero => self.zero(&e.ty),
            MirExprKind::Local(n) => self.local(n),
            MirExprKind::Field { base, field } => Ok(format!("{}.{}", self.expr(out, ind, base)?, st_ident(field))),
            MirExprKind::Unary { op: UnaryOp::Not, operand } => Ok(format!("NOT ({})", self.expr(out, ind, operand)?)),
            MirExprKind::Unary { op: UnaryOp::BitNot, operand } => self.bit_not(out, ind, operand),
            MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
                let v = self.expr(out, ind, operand)?;
                match operand.ty {
                    MirType::Int(w) => Ok(self.checked(out, ind, StHelper::Neg(w), &v, w)),
                    _ => Ok(format!("-({v})")),
                }
            }
            MirExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs } => self.logical(out, ind, *op == BinOp::And, lhs, rhs),
            MirExprKind::Binary { op, lhs, rhs } if op.is_bitwise() => self.bitwise(out, ind, *op, lhs, rhs),
            MirExprKind::Binary { op, lhs, rhs } => self.binary(out, ind, *op, lhs, rhs),
            MirExprKind::Cast(inner) => self.cast(out, ind, inner, &e.ty),
            MirExprKind::Call { callee, args } => self.user_call(out, ind, callee, args, &e.ty),
            MirExprKind::Record { .. } | MirExprKind::ArrayLit(_) => self.aggregate_temp(out, ind, e),
            MirExprKind::Variant { choice, tag, fields } if fields.is_empty() => self.variant(choice, *tag),
            MirExprKind::ArrayGet { array, index } => self.array_get(out, ind, array, index),
            MirExprKind::Rotate { left, value, count } => self.rotate(out, ind, *left, value, count),
            MirExprKind::BitCount(kind, value) => self.st_pop_count(out, ind, *kind, value),
            MirExprKind::Wrapping { op, lhs, rhs } => {
                use sal_mir::mir::WrapOp;
                let MirType::Int(w) = e.ty else { return Err(unsupported(TARGET, "wrapping on non-integer")); };
                let values = self.operands(out, ind, &[lhs, rhs])?;
                let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
                let (l, r) = (&values[0], &values[1]);
                if !w.is_signed() {
                    Ok(format!("(({l}) {sym} ({r}))"))
                } else {
                    let (t, u, b) = match w {
                        IntWidth::Int8 => ("SINT", "USINT", "BYTE"),
                        IntWidth::Int16 => ("INT", "UINT", "WORD"),
                        IntWidth::Int32 => ("DINT", "UDINT", "DWORD"),
                        IntWidth::Int64 => ("LINT", "ULINT", "LWORD"),
                        _ => return Err(unsupported(TARGET, "128-bit wrapping arithmetic")),
                    };
                    Ok(format!("{b}_TO_{t}({u}_TO_{b}({b}_TO_{u}({t}_TO_{b}({l})) {sym} {b}_TO_{u}({t}_TO_{b}({r}))))"))
                }
            }
            MirExprKind::Runtime { symbol, .. } => Err(unsupported(TARGET, format!("runtime builtin `{symbol}`"))),
            _ => Err(unsupported(TARGET, format!("expression of type `{:?}`", e.ty))),
        }
    }
}
