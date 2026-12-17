//! `SAL-MIR` expression printer for the Swift 6 emitter: locals and fields, calls (`&place`
//! for `edit`, with field-path aliasing failing closed), records / variants in declaration
//! order, bounds-checked arrays, `ArraySlice` views, the UTF-8 text and exact `Decimal`
//! runtime builtins, and the zero value of every lowered type.

#![forbid(unsafe_code)]

use super::swift_ops::{float_lit, int_lit, int_name, str_lit};
use super::swift_rt::swift_ident;
use super::swift_stmt::FnCx;
use super::{TARGET, TEMP_VIEW, heap_error, swift_ty, type_ident};
use crate::emit::EmitError;
use crate::emit::common::unsupported;
use crate::emit::float_math::{FloatLang, render_float_math};
use crate::emit::mir_common::{MirNode, check_mir_aliasing, mir_place_path};
use crate::emit::p112_views::render_view;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType, ViewOp};
use sal_core::ast::ParamMode;
use sal_core::builtins::BUILTIN_SPECS;

/// `true` for a literal or a local / field read (evaluating it can neither trap nor mutate).
// @sace-calls mir_place_path
pub(super) fn is_plain_read(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_)) || mir_place_path(e).is_some()
}

/// `true` if `value` reads exactly `place` (an assignment of a place to itself).
// @sace-calls mir_place_path
pub(super) fn reads_place(value: &MirExpr, place: &MirPlace) -> bool {
    mir_place_path(value).is_some_and(|p| p.first() == Some(&place.local.as_str()) && p[1..].iter().copied().eq(place.fields.iter().map(String::as_str)))
}

/// Fail-closed error for a runtime builtin outside [`SWIFT_RUNTIME`], named as in SAL (`listNew`).
// @sace-calls unsupported
pub(super) fn swift_runtime_error(symbol: &str) -> EmitError {
    let name = BUILTIN_SPECS.iter().find(|s| s.rt_symbol == symbol).map_or(symbol, |s| s.name);
    let why = "runtime builtins other than text and `Decimal` need the SAL heap runtime, which source emitters do not link yet";
    unsupported(TARGET, format!("call to `{name}`: {why}"))
}

impl FnCx<'_> {
    // @sace-calls int_lit
    // @sace-calls float_lit
    // @sace-calls str_lit
    // @sace-calls zero
    // @sace-calls local
    // @sace-calls swift_ident
    // @sace-calls unary
    // @sace-calls binary
    // @sace-calls cast
    // @sace-calls call
    // @sace-calls runtime
    // @sace-calls aggregate
    // @sace-calls array_len
    // @sace-calls view
    // @sace-calls heap_error
    // @sace-calls render_float_math
    // @sace-calls swift_proved
    pub(super) fn expr(&self, e: &MirExpr) -> Result<String, EmitError> {
        Ok(match &e.kind {
            MirExprKind::Int(n) => int_lit(&e.ty, *n)?,
            MirExprKind::Float(v) => float_lit(&e.ty, *v),
            MirExprKind::Bool(b) => b.to_string(),
            MirExprKind::Str(s) => str_lit(s),
            MirExprKind::DecLit(text) => format!("salDecLit(\"{text}\")"),
            MirExprKind::Zero => self.zero(&e.ty)?,
            MirExprKind::Local(n) => self.local(n),
            MirExprKind::Field { base, field } => format!("{}.{}", self.expr(base)?, swift_ident(field)),
            MirExprKind::Unary { op, operand } => self.unary(e, *op, operand)?,
            MirExprKind::Binary { op, lhs, rhs } => self.binary(e, *op, lhs, rhs)?,
            MirExprKind::Cast(inner) => self.cast(e, inner)?,
            MirExprKind::Call { callee, args } => self.call(callee, args)?,
            MirExprKind::Runtime { symbol, args, .. } => self.runtime(symbol, args)?,
            MirExprKind::Record { .. } | MirExprKind::Variant { .. } => self.aggregate(e)?,
            MirExprKind::ArrayLit(items) => {
                let items: Result<Vec<String>, EmitError> = items.iter().map(|x| self.expr(x)).collect();
                format!("[{}]", items?.join(", "))
            }
            // A certified index / count is used directly (`salIdx` / `salRot` check it).
            MirExprKind::ArrayGet { array, index } if self.swift_proved(MirNode::Expr(e), SiteKind::ArrayBounds) => format!("({})[Int(truncatingIfNeeded: {})]", self.expr(array)?, self.expr(index)?),
            MirExprKind::ArrayGet { array, index } => format!("({})[salIdx({}, {})]", self.expr(array)?, self.expr(index)?, array_len(&array.ty)?),
            MirExprKind::Rotate { left, value, count } if self.swift_proved(MirNode::Expr(e), SiteKind::RotateCount) => {
                format!("salRotBits({}, Int(truncatingIfNeeded: {}), left: {left})", self.expr(value)?, self.expr(count)?)
            }
            MirExprKind::Rotate { left, value, count } => format!("salRot({}, {}, left: {left})", self.expr(value)?, self.expr(count)?),
            MirExprKind::Wrapping { op, lhs, rhs } => {
                use sal_mir::mir::WrapOp;
                let sym = match op { WrapOp::Add => "&+", WrapOp::Sub => "&-", WrapOp::Mul => "&*" };
                format!("(({}) {sym} ({}))", self.expr(lhs)?, self.expr(rhs)?)
            }
            MirExprKind::BitCount(kind, value) => {
                use sal_mir::mir::BitCount;
                let method = match kind {
                    BitCount::Ones => "nonzeroBitCount",
                    BitCount::Leading => "leadingZeroBitCount",
                    BitCount::Trailing => "trailingZeroBitCount",
                };
                format!("Int64(({}).{method})", self.expr(value)?)
            }
            MirExprKind::View { op, args } => self.view(*op, args)?,
            MirExprKind::FloatMath { op, args } => {
                let vals = args.iter().map(|a| self.expr(a)).collect::<Result<Vec<_>, _>>()?;
                render_float_math(FloatLang::Swift, TARGET, *op, e.ty == MirType::Float32, &vals)?
            }
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => return Err(heap_error("`own` / `unbox`")),
        })
    }

    /// A `Bool` condition (integer conditions test `!= 0`).
    // @sace-calls expr
    pub(super) fn cond(&self, e: &MirExpr) -> Result<String, EmitError> {
        let c = self.expr(e)?;
        Ok(if e.ty == MirType::Bool { c } else { format!("(({c}) != 0)") })
    }

    /// `f(a, &place)` for a user function or extern.
    // @sace-calls check_mir_aliasing
    // @sace-calls expr
    // @sace-calls place
    // @sace-calls type_ident
    fn call(&self, callee: &str, args: &[MirArg]) -> Result<String, EmitError> {
        let fns = self.mir.functions.iter().filter(|f| f.name == callee).map(|f| &f.params);
        let params = fns.chain(self.mir.externs.iter().filter(|e| e.name == callee).map(|e| &e.params)).next();
        let modes: Vec<ParamMode> = params.map_or_else(Vec::new, |ps| ps.iter().map(|p| p.mode).collect());
        check_mir_aliasing(args, &modes, TARGET)?;
        let rendered: Result<Vec<String>, EmitError> = args.iter().map(|a| match a {
            MirArg::Value(v) => self.expr(v),
            MirArg::Place(p) => Ok(format!("&{}", self.place(p))),
        }).collect();
        Ok(format!("{}({})", type_ident(callee), rendered?.join(", ")))
    }

    /// `Record(f: v, ..)` / `Choice.Variant(f: v, ..)` with fields in declaration order.
    // @sace-calls expr
    // @sace-calls type_ident
    // @sace-calls swift_ident
    fn aggregate(&self, e: &MirExpr) -> Result<String, EmitError> {
        let (prefix, decl, given) = match &e.kind {
            MirExprKind::Record { name, fields } => (type_ident(name), self.mir.records.get(name).map(|r| &r.fields), fields),
            MirExprKind::Variant { choice, tag, fields } => {
                let v = self.mir.choices.get(choice).and_then(|c| c.variants.iter().find(|v| v.tag == *tag));
                let prefix = format!("{}.{}", type_ident(choice), v.map_or_else(String::new, |v| type_ident(&v.name)));
                (prefix, v.map(|v| &v.fields), fields)
            }
            _ => return Err(unsupported(TARGET, "aggregate literal")),
        };
        let decl = decl.ok_or_else(|| unsupported(TARGET, format!("unknown aggregate `{prefix}`")))?;
        if decl.is_empty() && matches!(e.kind, MirExprKind::Variant { .. }) {
            return Ok(prefix);
        }
        let mut parts = Vec::with_capacity(decl.len());
        for f in decl {
            let value = given.iter().find(|(n, _)| *n == f.name).ok_or_else(|| unsupported(TARGET, format!("missing field `{}` in `{prefix}`", f.name)))?;
            parts.push(format!("{}: {}", swift_ident(&f.name), self.expr(&value.1)?));
        }
        Ok(format!("{prefix}({})", parts.join(", ")))
    }

    /// The UTF-8 text and exact `Decimal` builtins; any other runtime builtin fails closed.
    // @sace-calls expr
    // @sace-calls swift_runtime_error
    fn runtime(&self, symbol: &str, args: &[MirExpr]) -> Result<String, EmitError> {
        let ops: Result<Vec<String>, EmitError> = args.iter().map(|a| self.expr(a)).collect();
        Ok(match (symbol, ops?.as_slice()) {
            ("sal_rt_str_eq", [a, b]) => format!("(({a}).utf8.elementsEqual(({b}).utf8))"),
            ("sal_rt_str_len", [s]) => format!("Int64(({s}).utf8.count)"),
            ("sal_rt_str_byte_at", [s, i]) => format!("salStrByteAt({s}, {i})"),
            ("sal_rt_str_concat", [a, b]) => format!("(({a}) + ({b}))"),
            ("sal_rt_dec_from_int", [v]) => format!("salCheckDec(Decimal(({v})))"),
            ("sal_rt_dec_from_scaled", [m, s]) => format!("salDecFromScaled(({m}), ({s}))"),
            ("sal_rt_dec_add", [a, b]) => format!("salDecAdd(({a}), ({b}))"),
            ("sal_rt_dec_sub", [a, b]) => format!("salDecSub(({a}), ({b}))"),
            ("sal_rt_dec_mul", [a, b]) => format!("salDecMul(({a}), ({b}))"),
            ("sal_rt_dec_eq", [a, b]) => format!("(({a}) == ({b}))"),
            ("sal_rt_dec_lt", [a, b]) => format!("(({a}) < ({b}))"),
            ("sal_rt_dec_mantissa", [v]) => format!("salDecMantissa(({v}))"),
            ("sal_rt_dec_scale", [v]) => format!("salDecScale(({v}))"),
            _ => return Err(swift_runtime_error(symbol)),
        })
    }

        /// `Slice<T>` views as `ArraySlice<T>` (bounds-checked by `salSubSlice` / `salSliceGet`).
    // @sace-calls expr
    // @sace-calls mir_place_path
    // @sace-calls render_view
    // @sace-calls heap_error
    fn view(&self, op: ViewOp, args: &[MirExpr]) -> Result<String, EmitError> {
        if op == ViewOp::AsSlice {
            match args {
                [a] if mir_place_path(a).is_none() => return Err(unsupported(TARGET, TEMP_VIEW)),
                [a] if matches!(a.ty, MirType::Array(..)) => {}
                _ => return Err(heap_error("`asSlice` over a non-Array")),
            }
        }
        let ops: Result<Vec<String>, EmitError> = args.iter().map(|a| self.expr(a)).collect();
        render_view(TARGET, op, &ops?, "", 0).ok_or_else(|| heap_error("`StrSlice` views"))
    }

    /// The all-zero value of `ty` (a fallthrough default or a branch result before its arm).
    // @sace-calls int_name
    // @sace-calls swift_ty
    // @sace-calls type_ident
    // @sace-calls swift_ident
    // @sace-calls heap_error
    pub(super) fn zero(&self, ty: &MirType) -> Result<String, EmitError> {
        let fields = |prefix: String, fs: &[sal_mir::mir::MirField]| -> Result<String, EmitError> {
            let parts: Result<Vec<String>, EmitError> = fs.iter().map(|f| Ok(format!("{}: {}", swift_ident(&f.name), self.zero(&f.ty)?))).collect();
            Ok(format!("{prefix}({})", parts?.join(", ")))
        };
        Ok(match ty {
            MirType::Int(w) => format!("{}(0)", int_name(*w)),
            MirType::Float32 => "Float(0)".to_string(),
            MirType::Float64 => "Double(0)".to_string(),
            MirType::Decimal => "Decimal(0)".to_string(),
            MirType::Bool => "false".to_string(),
            MirType::String => "\"\"".to_string(),
            MirType::Unit => "()".to_string(),
            MirType::Record(n) => fields(type_ident(n), self.mir.records.get(n).map_or(&[], |r| r.fields.as_slice()))?,
            MirType::Choice(n) => match self.mir.choices.get(n).and_then(|c| c.variants.first()) {
                Some(v) if v.fields.is_empty() => format!("{}.{}", type_ident(n), type_ident(&v.name)),
                Some(v) => fields(format!("{}.{}", type_ident(n), type_ident(&v.name)), &v.fields)?,
                None => return Err(unsupported(TARGET, format!("empty choice `{n}`"))),
            },
            MirType::Array(elem, len) => format!("Array(repeating: {}, count: {len})", self.zero(elem)?),
            MirType::Slice(elem) => format!("ArraySlice<{}>()", swift_ty(elem)?),
            MirType::Bytes => "[UInt8]()".to_string(),
            other => return Err(heap_error(&format!("`{other:?}`"))),
        })
    }
}

/// The length of a fixed-size array type.
fn array_len(ty: &MirType) -> Result<usize, EmitError> {
    match ty {
        MirType::Array(_, len) => Ok(*len),
        other => Err(unsupported(TARGET, format!("array access on `{other:?}`"))),
    }
}
