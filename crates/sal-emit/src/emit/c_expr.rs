//! C11 expression printer over `SAL-MIR`. C11 leaves the order of function arguments, binary
//! operands (other than `&&` / `||`), and initializer lists unspecified, so [`FnCx::seq`]
//! renders operands left to right and hoists an earlier operand into an ordered temporary
//! whenever a later one has effects (a call, an `edit`, or a trapping checked operation) or
//! needed setup statements; a right `&&` / `||` operand that needs setup stays lazy.
//! Every rendering returns `(code, effectful)`; setup statements go to `pre` in order. Under
//! `--fault=flag` a value that may raise `sal_fault` ([`may_fault`]) is bound and polled at once,
//! and a foreign extern is called through its standalone shim (`c_ffi`).

#![forbid(unsafe_code)]

use super::c_conv::{cast, dec_binary, index_helper, may_fault, popcount_helper, runtime, shift_helper, str_compare, view};
use super::c_ffi::{is_shimmed, shim_name};
use super::c_fn::FnCx;
use super::c_ops::{TARGET, c_decimal_lit, c_decl, c_float_lit, c_ident, c_int_lit_typed, c_local, c_str_lit, c_type, c_zero, strip_outer_parens};
use super::c_runtime::{c_width_suffix, c_width_type};
use super::super::{EmitError, unsupported};
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirParam, MirPlace, MirType, ViewOp, extern_symbol};
use sal_core::ast::{BinOp, ParamMode, UnaryOp};
use std::fmt::Write as _;

type Out = Result<(String, bool), EmitError>;

/// `true` for operands whose value no later effect can change (literals).
fn is_lit(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero)
}

/// `x.a.b` of a local path expression as `["x", "a", "b"]`.
fn expr_path(e: &MirExpr) -> Option<Vec<&str>> {
    match &e.kind {
        MirExprKind::Local(n) => Some(vec![n.as_str()]),
        MirExprKind::Field { base, field } => expr_path(base).map(|mut p| {
            p.push(field);
            p
        }),
        _ => None,
    }
}

/// MVS aliasing (checked by `sal-core`, re-checked here so unchecked modules fail closed): two
/// place arguments conflict iff one path is a prefix of the other and either is `edit` / `take`
/// (`take` moves the whole root).
// @sace-calls expr_path
fn check_aliasing(args: &[MirArg], params: &[MirParam]) -> Result<(), EmitError> {
    let mut seen: Vec<(Vec<&str>, ParamMode)> = Vec::with_capacity(args.len());
    for (arg, param) in args.iter().zip(params) {
        let (mut path, mode) = match arg {
            MirArg::Place(p) => (std::iter::once(p.local.as_str()).chain(p.fields.iter().map(String::as_str)).collect(), ParamMode::Edit),
            MirArg::Value(e) => match expr_path(e) {
                Some(path) => (path, param.mode),
                None => continue,
            },
        };
        if mode == ParamMode::Take {
            path.truncate(1);
        }
        if seen.iter().any(|(prev, m)| prev.iter().zip(&path).all(|(a, b)| a == b) && (*m != ParamMode::Read || mode != ParamMode::Read)) {
            return Err(unsupported(TARGET, format!("aliased `edit` argument `{}`", path.join("."))));
        }
        seen.push((path, mode));
    }
    Ok(())
}

impl FnCx<'_> {
    /// `true` if `choice` is a tagged union (some variant has a payload).
    pub fn has_payload(&self, choice: &str) -> bool {
        self.m.choices.get(choice).is_some_and(|c| c.variants.iter().any(|v| !v.fields.is_empty()))
    }

    /// `x`, `x.a.b`, `(*p)`, `p->a.b` for a local path (`None` for any other expression).
    // @sace-calls c_local
    // @sace-calls c_ident
    pub fn path_str(&self, e: &MirExpr) -> Option<String> {
        match &e.kind {
            MirExprKind::Local(n) if self.ptrs.contains(n.as_str()) => Some(format!("(*{})", c_local(n))),
            MirExprKind::Local(n) => Some(c_local(n)),
            MirExprKind::Field { base, field } => match &base.kind {
                MirExprKind::Local(n) if self.ptrs.contains(n.as_str()) => Some(format!("{}->{}", c_local(n), c_ident(field))),
                _ => Some(format!("{}.{}", self.path_str(base)?, c_ident(field))),
            },
            _ => None,
        }
    }

    /// The lvalue of an assignable place.
    // @sace-calls c_local
    // @sace-calls c_ident
    pub fn place_str(&self, place: &MirPlace) -> String {
        let root = c_local(&place.local);
        let mut fields = String::new();
        for f in &place.fields {
            let _ = write!(fields, ".{}", c_ident(f));
        }
        match (self.ptrs.contains(place.local.as_str()), fields.strip_prefix('.')) {
            (true, Some(rest)) => format!("{root}->{rest}"),
            (true, None) => format!("(*{root})"),
            (false, _) => format!("{root}{fields}"),
        }
    }

    /// Binds rendered `value` of type `ty` to a fresh temporary inserted at `pre[at]`.
    // @sace-calls fresh
    // @sace-calls c_decl
    // @sace-calls note_secret_temp
    pub fn hoist(&mut self, ty: &MirType, value: &str, pre: &mut Vec<String>, at: usize) -> Result<String, EmitError> {
        if *ty == MirType::Unit {
            return Ok(value.to_string());
        }
        let tmp = self.fresh();
        let decl = c_decl(ty, &tmp, self.uses)?;
        let line = if matches!(ty, MirType::Array(..)) {
            self.uses.uses_memcpy = true;
            format!("{decl}; memcpy({tmp}, {value}, sizeof({tmp}));")
        } else {
            format!("{decl} = {value};")
        };
        pre.insert(at, line);
        self.note_secret_temp(&tmp, ty, &mut pre[at + 1..])?;
        Ok(tmp)
    }

    /// Renders `es` left to right; `.1[i]` is `true` when operand `i` was hoisted.
    // @sace-calls rv
    // @sace-calls hoist
    // @sace-calls is_lit
    pub fn seq(&mut self, es: &[&MirExpr], pre: &mut Vec<String>) -> Result<(Vec<String>, Vec<bool>, bool), EmitError> {
        let (mut vals, mut meta) = (Vec::with_capacity(es.len()), Vec::with_capacity(es.len()));
        for e in es {
            let (v, eff) = self.rv(e, pre)?;
            vals.push(v);
            meta.push((pre.len(), eff, is_lit(e)));
        }
        let (mut hoisted, mut any_eff) = (vec![false; es.len()], false);
        let (mut later_eff, mut later_non_lit) = (false, false);
        for i in (0..es.len()).rev() {
            let (pos, eff, lit) = meta[i];
            if (!lit && (pos < pre.len() || later_eff)) || (eff && later_non_lit) {
                vals[i] = self.hoist(&es[i].ty, &vals[i], pre, pos)?;
                hoisted[i] = true;
            } else {
                any_eff |= eff;
            }
            later_eff |= eff;
            later_non_lit |= !lit;
        }
        Ok((vals, hoisted, any_eff))
    }

    // @sace-calls seq
    fn seq2(&mut self, a: &MirExpr, b: &MirExpr, pre: &mut Vec<String>) -> Result<(String, String, bool), EmitError> {
        let (vals, _, eff) = self.seq(&[a, b], pre)?;
        let mut it = vals.into_iter();
        match (it.next(), it.next()) {
            (Some(x), Some(y)) => Ok((x, y, eff)),
            _ => Err(unsupported(TARGET, "binary operands")),
        }
    }

    /// Renders `e` as a C rvalue (setup statements, if any, are appended to `pre`); under
    /// `--fault=flag` a value that may fault is bound and polled ([`FnCx::fault_guard`]).
    // @sace-calls rv_kind
    // @sace-calls may_fault
    // @sace-calls fault_guard
    pub fn rv(&mut self, e: &MirExpr, pre: &mut Vec<String>) -> Out {
        let (code, eff) = self.rv_kind(e, pre)?;
        if self.uses.fault_flag && may_fault(e) {
            return Ok((self.fault_guard(&e.ty, code, pre)?, true));
        }
        Ok((code, eff))
    }

    /// The C rendering of `e` itself.
    // @sace-calls c_int_lit_typed
    // @sace-calls c_float_lit
    // @sace-calls c_str_lit
    // @sace-calls c_decimal_lit
    // @sace-calls zero_value
    // @sace-calls path_str
    // @sace-calls unary
    // @sace-calls binary
    // @sace-calls cast
    // @sace-calls call
    // @sace-calls seq
    // @sace-calls runtime
    // @sace-calls ctor
    // @sace-calls indexed
    // @sace-calls view_expr
    // @sace-calls popcount_helper
    fn rv_kind(&mut self, e: &MirExpr, pre: &mut Vec<String>) -> Out {
        Ok(match &e.kind {
            MirExprKind::Int(n) if e.ty == MirType::Bool => ((*n != 0).to_string(), false),
            MirExprKind::Int(n) => (c_int_lit_typed(*n, e.ty.int_width())?, false),
            MirExprKind::Float(v) => (c_float_lit(*v, e.ty == MirType::Float32)?, false),
            MirExprKind::Bool(b) => (b.to_string(), false),
            MirExprKind::Str(s) => (c_str_lit(s)?, false),
            MirExprKind::DecLit(text) => (c_decimal_lit(text, self.uses)?, false),
            MirExprKind::Zero => (self.zero_value(&e.ty)?, false),
            MirExprKind::Local(_) | MirExprKind::Field { .. } if self.path_str(e).is_some() => (self.path_str(e).unwrap_or_default(), false),
            MirExprKind::Local(n) => return Err(unsupported(TARGET, format!("local `{n}`"))),
            MirExprKind::Field { base, field } => {
                let (b, eff) = self.rv(base, pre)?;
                (format!("{b}.{}", c_ident(field)), eff)
            }
            MirExprKind::Unary { op, operand } => self.unary(*op, operand, &e.ty, pre)?,
            MirExprKind::Binary { op, lhs, rhs } => self.binary(*op, lhs, rhs, pre)?,
            MirExprKind::Cast(inner) => {
                let (v, eff) = self.rv(inner, pre)?;
                let (code, traps) = cast(&inner.ty, &e.ty, &v, self.uses)?;
                (code, eff || traps)
            }
            MirExprKind::Call { callee, args } => self.call(callee, args, pre)?,
            MirExprKind::Runtime { symbol, args, .. } => {
                let (vals, _, eff) = self.seq(&args.iter().collect::<Vec<_>>(), pre)?;
                let (code, traps) = runtime(symbol, &vals, self.uses)?;
                (code, eff || traps)
            }
            MirExprKind::Record { name, fields } => self.ctor(name, None, fields, pre)?,
            MirExprKind::Variant { choice, tag, fields } => self.ctor(choice, Some(*tag), fields, pre)?,
            MirExprKind::ArrayLit(items) => {
                let MirType::Array(elem, n) = &e.ty else { return Err(unsupported(TARGET, "untyped array literal")) };
                if matches!(**elem, MirType::Array(..)) {
                    return Err(unsupported(TARGET, "nested Array element access"));
                }
                let (vals, _, eff) = self.seq(&items.iter().collect::<Vec<_>>(), pre)?;
                (format!("({}[{n}]){{ {} }}", c_type(elem, self.uses)?, vals.join(", ")), eff)
            }
            MirExprKind::ArrayGet { array, index } => self.indexed(array, index, pre)?,
            MirExprKind::Rotate { left, value, count } => {
                let (v, c, _) = self.seq2(value, count, pre)?;
                let (Some(w), Some(cw)) = (value.ty.int_width(), count.ty.int_width()) else { return Err(unsupported(TARGET, "rotate operands")) };
                (format!("{}({v}, {c})", shift_helper(self.uses, if *left { "rotl" } else { "rotr" }, w, cw)), true)
            }
            MirExprKind::Wrapping { op, lhs, rhs } => {
                use sal_core::numeric::IntWidth;
                use sal_mir::mir::WrapOp;
                let (l, r, eff) = self.seq2(lhs, rhs, pre)?;
                let Some(w) = lhs.ty.int_width() else { return Err(unsupported(TARGET, "wrapping operands")) };
                let uw = match w {
                    IntWidth::Int8 | IntWidth::UInt8 => IntWidth::UInt8,
                    IntWidth::Int16 | IntWidth::UInt16 => IntWidth::UInt16,
                    IntWidth::Int32 | IntWidth::UInt32 => IntWidth::UInt32,
                    IntWidth::Int64 | IntWidth::UInt64 => IntWidth::UInt64,
                    IntWidth::Int128 | IntWidth::UInt128 => IntWidth::UInt128,
                };
                let (t, ut) = (c_width_type(w), c_width_type(uw));
                let carrier = if w.bit_width() == 128 { ut } else { "uint64_t" };
                let sym = match op { WrapOp::Add => "+", WrapOp::Sub => "-", WrapOp::Mul => "*" };
                (format!("({t})({ut})(({carrier})({ut})({l}) {sym} ({carrier})({ut})({r}))"), eff)
            }
            MirExprKind::BitCount(kind, value) => {
                let (v, eff) = self.rv(value, pre)?;
                let Some(w) = value.ty.int_width() else { return Err(unsupported(TARGET, "bit count operand")) };
                (format!("{}({v})", popcount_helper(self.uses, *kind, w)), eff)
            }
            MirExprKind::View { op, args } => self.view_expr(*op, args, pre)?,
            MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) => return Err(unsupported(TARGET, "Own<T> boxes")),
        })
    }

    /// The zero value of `ty` as an rvalue (`(T[N]){0}` for arrays).
    // @sace-calls c_zero
    // @sace-calls c_decl
    fn zero_value(&mut self, ty: &MirType) -> Result<String, EmitError> {
        match ty {
            MirType::Unit => Ok("((void)0)".to_string()),
            MirType::Array(..) => Ok(format!("({}){{0}}", c_decl(ty, "", self.uses)?.replace(" [", "["))),
            _ => c_zero(ty, self.uses),
        }
    }

    // @sace-calls rv
    // @sace-calls strip_outer_parens
    // @sace-calls c_width_type
    // @sace-calls c_width_suffix
    fn unary(&mut self, op: UnaryOp, operand: &MirExpr, ty: &MirType, pre: &mut Vec<String>) -> Out {
        let (v, eff) = self.rv(operand, pre)?;
        Ok(match (op, ty) {
            (UnaryOp::Not, _) => (format!("!({})", strip_outer_parens(&v)), eff),
            (UnaryOp::BitNot, MirType::Int(w)) => (format!("(({})~{v})", c_width_type(*w)), eff),
            // Unsigned `-u` traps unless `u == 0` (like Rust, ST, and JS).
            (UnaryOp::Neg, MirType::Int(w)) => {
                self.uses.arith_widths.insert(*w);
                (format!("sal_neg_{}({v})", c_width_suffix(*w)), true)
            }
            (UnaryOp::Neg, MirType::Float32 | MirType::Float64) => (format!("-({v})"), eff),
            (UnaryOp::Neg, MirType::Decimal) => {
                self.uses.uses_decimal = true;
                (format!("sal_dec_neg({v})"), true)
            }
            _ => return Err(unsupported(TARGET, format!("unary `{op:?}` on `{ty:?}`"))),
        })
    }

    /// `&&` / `||` keep a right operand that needs setup lazy (`bool t = l; if (t) { …; t = r; }`).
    // @sace-calls rv
    // @sace-calls fresh
    fn logical(&mut self, and: bool, lhs: &MirExpr, rhs: &MirExpr, pre: &mut Vec<String>) -> Out {
        let (l, l_eff) = self.rv(lhs, pre)?;
        // Temporaries of a lazy right operand live in a nested block: never scrubbed outside it.
        let (mut rhs_pre, outer) = (Vec::new(), self.secret_temps.take());
        let (r, r_eff) = self.rv(rhs, &mut rhs_pre)?;
        self.secret_temps = outer;
        let tok = if and { "&&" } else { "||" };
        if rhs_pre.is_empty() {
            return Ok((format!("({l} {tok} {r})"), l_eff || r_eff));
        }
        let tmp = self.fresh();
        let mut block = format!("bool {tmp} = {l};\nif ({}{tmp}) {{\n", if and { "" } else { "!" });
        for line in rhs_pre.iter().flat_map(|chunk| chunk.lines()) {
            let _ = writeln!(block, "    {line}");
        }
        let _ = write!(block, "    {tmp} = {r};\n}}");
        pre.push(block);
        Ok((tmp, false))
    }

    // @sace-calls logical
    // @sace-calls seq2
    // @sace-calls dec_binary
    // @sace-calls str_compare
    // @sace-calls shift_helper
    // @sace-calls c_width_type
    // @sace-calls c_width_suffix
    fn binary(&mut self, op: BinOp, lhs: &MirExpr, rhs: &MirExpr, pre: &mut Vec<String>) -> Out {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.logical(op == BinOp::And, lhs, rhs, pre);
        }
        let (l, r, eff) = self.seq2(lhs, rhs, pre)?;
        let compare = matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge);
        Ok(match (&lhs.ty, op) {
            (MirType::Decimal, _) => (dec_binary(op, &l, &r, self.uses)?, true),
            (MirType::String, _) => (str_compare(op, &l, &r, self.uses)?, eff),
            (_, _) if compare => (format!("({l} {op} {r})"), eff),
            (MirType::Int(w), BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem) => {
                self.uses.arith_widths.insert(*w);
                let tag = match op { BinOp::Add => "add", BinOp::Sub => "sub", BinOp::Mul => "mul", BinOp::Div => "div", _ => "rem" };
                (format!("sal_{tag}_{}({l}, {r})", c_width_suffix(*w)), true)
            }
            (MirType::Int(w), BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) => {
                let sym = match op { BinOp::BitAnd => "&", BinOp::BitOr => "|", _ => "^" };
                (format!("(({})({l} {sym} {r}))", c_width_type(*w)), eff)
            }
            (MirType::Int(w), BinOp::Shl | BinOp::Shr) => {
                let cw = rhs.ty.int_width().ok_or_else(|| unsupported(TARGET, "shift count"))?;
                let name = shift_helper(self.uses, if op == BinOp::Shl { "shl" } else { "shr" }, *w, cw);
                (format!("{name}({l}, {r})"), true)
            }
            (MirType::Float32 | MirType::Float64, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div) => (format!("({l} {op} {r})"), eff),
            (ty, _) => return Err(unsupported(TARGET, format!("`{op}` on `{ty:?}`"))),
        })
    }

    /// A user function / extern call (`edit` places by address, `read` records by pointer).
    // @sace-calls seq
    // @sace-calls fn_symbol
    // @sace-calls extern_symbol
    // @sace-calls c_ident
    // @sace-calls edit_arg
    // @sace-calls c_type
    // @sace-calls c_decl
    // @sace-calls check_aliasing
    // @sace-calls is_shimmed
    // @sace-calls shim_name
    fn call(&mut self, callee: &str, args: &[MirArg], pre: &mut Vec<String>) -> Out {
        let m = self.m;
        let values: Vec<&MirExpr> = args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect();
        let (name, params) = match (m.function(callee), m.extern_fn(callee)) {
            (Some(f), _) => (self.uses.fn_symbol(callee), f.params.as_slice()),
            (None, Some(x)) if !self.uses.native_header && is_shimmed(&x.name) => (shim_name(&x.name), x.params.as_slice()),
            (None, Some(x)) => (c_ident(extern_symbol(callee)), x.params.as_slice()),
            (None, None) => return Err(unsupported(TARGET, format!("call to `{callee}`"))),
        };
        check_aliasing(args, params)?;
        let (vals, hoisted, _) = self.seq(&values, pre)?;
        let mut rendered = Vec::with_capacity(args.len());
        let mut next = vals.into_iter().zip(hoisted).zip(values);
        for (arg, param) in args.iter().zip(params) {
            match arg {
                MirArg::Place(p) => rendered.push(self.edit_arg(p)),
                MirArg::Value(_) => {
                    let Some(((v, hoisted), e)) = next.next() else { return Err(unsupported(TARGET, "call arguments")) };
                    let by_ptr = param.mode == ParamMode::Read && matches!(param.ty, MirType::Record(_));
                    let row = match &param.ty { MirType::Array(row, _) if matches!(**row, MirType::Array(..)) => Some(&**row), _ => None };
                    rendered.push(match (&e.kind, by_ptr) {
                        // A 2-D row pointer converts across `const` only explicitly (the callee
                        // never writes a `read` array).
                        (_, false) => match row {
                            Some(row) => format!("({})({v})", c_decl(row, "(*)", self.uses)?),
                            None => v,
                        },
                        (MirExprKind::Local(n), true) if !hoisted && self.ptrs.contains(n.as_str()) => c_local(n),
                        _ if hoisted || self.path_str(e).is_some() => format!("&{v}"),
                        _ => format!("(&(const {}[1]){{ {v} }}[0])", c_type(&param.ty, self.uses)?),
                    });
                }
            }
        }
        Ok((format!("{name}({})", rendered.join(", ")), true))
    }

    /// An `edit` argument: arrays pass themselves, pointer parameters pass through.
    // @sace-calls place_str
    // @sace-calls c_local
    fn edit_arg(&self, p: &MirPlace) -> String {
        if matches!(p.ty, MirType::Array(..)) {
            self.place_str(p)
        } else if p.fields.is_empty() && self.ptrs.contains(p.local.as_str()) {
            c_local(&p.local)
        } else {
            format!("&{}", self.place_str(p))
        }
    }

    /// Bounds-checked `array[index]` read.
    // @sace-calls seq2
    // @sace-calls index_helper
    fn indexed(&mut self, array: &MirExpr, index: &MirExpr, pre: &mut Vec<String>) -> Out {
        let MirType::Array(elem, n) = &array.ty else { return Err(unsupported(TARGET, "index into a non-Array")) };
        if matches!(**elem, MirType::Array(..)) {
            return Err(unsupported(TARGET, "nested Array element access"));
        }
        let cw = index.ty.int_width().ok_or_else(|| unsupported(TARGET, "array index type"))?;
        let (a, i, _) = self.seq2(array, index, pre)?;
        Ok((format!("({a}[{}({i}, {n}u)])", index_helper(self.uses, cw)), true))
    }

    /// `asSlice` borrows a variable or field only: a view over a temporary would dangle.
    // @sace-calls path_str
    // @sace-calls seq
    // @sace-calls view
    fn view_expr(&mut self, op: ViewOp, args: &[MirExpr], pre: &mut Vec<String>) -> Out {
        if op == ViewOp::AsSlice && args.first().is_none_or(|a| self.path_str(a).is_none()) {
            return Err(unsupported(TARGET, "`asSlice` over a temporary array (bind it with `let` and borrow the variable)"));
        }
        let (vals, _, eff) = self.seq(&args.iter().collect::<Vec<_>>(), pre)?;
        let tys: Vec<MirType> = args.iter().map(|a| a.ty.clone()).collect();
        let (code, traps) = view(op, &tys, &vals, self.uses)?;
        Ok((code, eff || traps))
    }
}
