use super::{Eval, EvalValue, SalFault, Value, runtime};
use crate::bigdec::BigDec;
use sal_core::checker::SymbolTable;
use sal_core::numeric::{IntWidth, checked_decimal_to_int, checked_f32_to_i128, checked_f32_to_u128, checked_f64_to_i128, checked_f64_to_u128};
use sal_core::{BinOp, Decimal128, TypeExpr};
use std::cmp::Ordering;

pub(super) fn type_name(ty: &TypeExpr) -> &str {
    if let TypeExpr::Named(name) = ty {
        SymbolTable::canonical_type_name(name)
    } else {
        ""
    }
}

macro_rules! integer_types {
    ($($name:literal => $kind:ident($inner:ty)),+ $(,)?) => {
        pub(super) fn make_int(n: i128, ty: &str) -> Option<Value> {
            match ty { $($name => <$inner>::try_from(n).ok().map(Value::$kind),)+ _ => None }
        }
        pub(super) fn type_of(value: &Value) -> Option<TypeExpr> {
            Some(TypeExpr::named(match value {
                $(Value::$kind(_) => $name,)+
                Value::PoolHandle { .. } => "Int",
                Value::Float32(_) => "Float32",
                Value::Float64(_) => "Float",
                Value::Decimal(..) => "Decimal",
                Value::List(items) => {
                    let elem = Box::new(type_of(items.first()?)?);
                    return Some(TypeExpr::Array { elem, size: items.len() });
                }
                _ => return None,
            }))
        }
        impl EvalValue {
            #[must_use]
            pub fn as_i64(&self) -> Option<i64> {
                match *self { $(Self::$kind(n) => i64::try_from(n).ok(),)+ _ => None }
            }
        }
        impl Value {
            pub(super) fn as_i64(&self) -> Option<i64> { i64::try_from(self.integer()?).ok() }
            pub(super) fn ordered_integer(&self) -> Option<sal_core::numeric::wide::WideInt> {
                if let Value::UInt128(n) = self { return Some((*n).into()); }
                self.integer().map(Into::into)
            }
            pub(super) fn integer(&self) -> Option<i128> {
                match *self {
                    $(Value::$kind(n) => i128::try_from(n).ok(),)+
                    Value::PoolHandle { slot, r#gen, .. } =>
                        Some(i128::from(r#gen) << 32 | i128::try_from(slot).ok()?),
                    _ => None,
                }
            }
        }
    };
}

integer_types!("Int" => Int(i64), "Int8" => Int8(i8), "Int16" => Int16(i16), "Int32" => Int32(i32),
    "UInt8" => UInt8(u8), "UInt16" => UInt16(u16), "UInt32" => UInt32(u32), "UInt64" => UInt64(u64),
    "Int128" => Int128(i128), "UInt128" => UInt128(u128));

pub(super) fn int_literal(n: i128, hint: Option<&TypeExpr>) -> Eval {
    let ty = hint.map_or("Int", type_name);
    if ty == "Decimal" {
        return decimal_result(Decimal128::from_scaled(n, 0));
    }
    let ty = if sal_core::IntWidth::from_type_name(ty).is_some() {
        ty
    } else {
        "Int"
    };
    make_int(n, ty).ok_or(SalFault::Overflow)
}

pub(super) fn float_literal(n: f64, raw: &str, hint: Option<&TypeExpr>) -> Eval {
    match hint.map(type_name) {
        Some("Decimal") => decimal_result(Decimal128::parse_str(raw)),
        Some("Float32") => raw
            .parse::<f32>()
            .map(Value::Float32)
            .map_err(|_| runtime("invalid Float32 literal")),
        _ => Ok(Value::Float64(n)),
    }
}

fn decimal_result(result: Result<Decimal128, sal_core::ArithError>) -> Eval {
    result
        .map(|v| Value::Decimal(v.mantissa(), v.scale()))
        .map_err(|_| SalFault::Overflow)
}

fn integer_op(op: BinOp, a: i128, b: i128) -> Eval<i128> {
    if b == 0 && matches!(op, BinOp::Div | BinOp::Rem) {
        return Err(SalFault::DivByZero);
    }
    match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        BinOp::Rem => a.checked_rem(b),
        _ => return Err(runtime("expected integer arithmetic")),
    }
    .ok_or(SalFault::Overflow)
}

pub(super) fn negate(value: Value) -> Eval {
    match value {
        Value::Float32(n) => Ok(Value::Float32(-n)),
        Value::Float64(n) => Ok(Value::Float64(-n)),
        Value::Decimal(n, s) => n
            .checked_neg()
            .map(|n| Value::Decimal(n, s))
            .ok_or(SalFault::Overflow),
        _ => numeric(
            BinOp::Sub,
            &int_literal(0, type_of(&value).as_ref())?,
            &value,
        ),
    }
}

fn compare(op: BinOp, ordering: Option<Ordering>) -> Option<Value> {
    use Ordering::{Equal, Greater, Less};
    Some(Value::Bool(match op {
        BinOp::Eq => ordering == Some(Equal),
        BinOp::Ne => ordering != Some(Equal),
        BinOp::Lt => ordering == Some(Less),
        BinOp::Le => matches!(ordering, Some(Less | Equal)),
        BinOp::Gt => ordering == Some(Greater),
        BinOp::Ge => matches!(ordering, Some(Greater | Equal)),
        _ => return None,
    }))
}

macro_rules! float_op {
    ($op:expr, $a:expr, $b:expr, $width:ident) => {
        match $op {
            BinOp::Add => Ok(Value::$width($a + $b)),
            BinOp::Sub => Ok(Value::$width($a - $b)),
            BinOp::Mul => Ok(Value::$width($a * $b)),
            BinOp::Div => Ok(Value::$width($a / $b)),
            BinOp::Rem => Ok(Value::$width($a % $b)),
            op => {
                compare(op, (*$a).partial_cmp($b)).ok_or_else(|| runtime("invalid float operator"))
            }
        }
    };
}

pub(super) fn numeric(op: BinOp, left: &Value, right: &Value) -> Eval {
    if let (Value::UInt128(a), Value::UInt128(b)) = (left, right) {
        if let Some(value) = compare(op, Some(a.cmp(b))) {
            return Ok(value);
        }
        if *b == 0 && matches!(op, BinOp::Div | BinOp::Rem) {
            return Err(SalFault::DivByZero);
        }
        return match op {
            BinOp::Add => a.checked_add(*b),
            BinOp::Sub => a.checked_sub(*b),
            BinOp::Mul => a.checked_mul(*b),
            BinOp::Div => a.checked_div(*b),
            BinOp::Rem => a.checked_rem(*b),
            _ => return Err(runtime("expected integer arithmetic")),
        }.map(Value::UInt128).ok_or(SalFault::Overflow);
    }
    if let (Some(a), Some(b)) = (left.integer(), right.integer()) {
        if let Some(value) = compare(op, Some(a.cmp(&b))) {
            return Ok(value);
        }
        let ty = type_of(left).ok_or_else(|| runtime("expected integer type"))?;
        let name = type_name(&ty);
        if op == BinOp::Rem
            && b == -1
            && sal_core::IntWidth::from_type_name(name)
                .is_some_and(|w| w.is_signed() && a == w.min_val())
        {
            return Err(SalFault::Overflow);
        }
        return make_int(integer_op(op, a, b)?, name).ok_or(SalFault::Overflow);
    }
    match (left, right) {
        (Value::Float32(a), Value::Float32(b)) => float_op!(op, a, b, Float32),
        (Value::Float64(a), Value::Float64(b)) => float_op!(op, a, b, Float64),
        (Value::Decimal(a, sa), Value::Decimal(b, sb)) => {
            let a = BigDec::from_i128_scaled(*a, u32::from(*sa));
            let b = BigDec::from_i128_scaled(*b, u32::from(*sb));
            let result = match op {
                BinOp::Add => a.add(&b),
                BinOp::Sub => a.sub(&b),
                BinOp::Mul => a.mul(&b),
                op => {
                    return compare(op, Some(a.cmp_val(&b)))
                        .ok_or_else(|| runtime("unsupported exact decimal operation"));
                }
            };
            result
                .to_checked_dec128()
                .map(|(n, s)| Value::Decimal(n, s))
                .map_err(|_| SalFault::Overflow)
        }
        _ if op == BinOp::Eq => Ok(Value::Bool(left == right)),
        _ if op == BinOp::Ne => Ok(Value::Bool(left != right)),
        _ => Err(runtime(format!("invalid operands for {op}"))),
    }
}

/// Shift or rotate count, trapping on negative counts or counts `>= bits`.
fn bit_count(count: &Value, bits: u32) -> Eval<u32> {
    let n = match count {
        Value::UInt128(n) => i128::try_from(*n).map_err(|_| SalFault::Overflow)?,
        _ => count.integer().ok_or_else(|| runtime("bit count must be an integer"))?,
    };
    u32::try_from(n)
        .ok()
        .filter(|n| *n < bits)
        .ok_or(SalFault::Overflow)
}

// @sace-calls bit_count
macro_rules! bitwise_types {
    ($($kind:ident($inner:ty)),+ $(,)?) => {
        /// Exact bitwise semantics: `>>` is arithmetic on signed and logical on unsigned types.
        pub(super) fn bitwise(op: BinOp, left: &Value, right: &Value) -> Eval {
            match left {
                $(Value::$kind(a) => {
                    let a = *a;
                    let out = match (op, right) {
                        (BinOp::Shl, count) => a.checked_shl(bit_count(count, <$inner>::BITS)?),
                        (BinOp::Shr, count) => a.checked_shr(bit_count(count, <$inner>::BITS)?),
                        (BinOp::BitAnd, Value::$kind(b)) => Some(a & *b),
                        (BinOp::BitOr, Value::$kind(b)) => Some(a | *b),
                        (BinOp::BitXor, Value::$kind(b)) => Some(a ^ *b),
                        _ => return Err(runtime(format!("invalid operands for {op}"))),
                    };
                    out.map(Value::$kind).ok_or(SalFault::Overflow)
                })+
                _ => Err(runtime(format!("bitwise {op} requires integer operands"))),
            }
        }
        pub(super) fn bit_not(value: Value) -> Eval {
            match value {
                $(Value::$kind(a) => Ok(Value::$kind(!a)),)+
                _ => Err(runtime("`~` requires an integer operand")),
            }
        }
        /// `rotateLeft` / `rotateRight`, trapping on counts outside `0..bits`.
        pub(super) fn rotate(left_rotate: bool, value: &Value, count: &Value) -> Eval {
            match value {
                $(Value::$kind(a) => {
                    let n = bit_count(count, <$inner>::BITS)?;
                    Ok(Value::$kind(if left_rotate { a.rotate_left(n) } else { a.rotate_right(n) }))
                })+
                _ => Err(runtime("rotate requires an integer value")),
            }
        }
        /// Fault-free two's-complement wrapping `+`/`-`/`*` (never traps).
        pub(super) fn wrapping_arith(name: &str, lhs: &Value, rhs: &Value) -> Eval {
            match (lhs, rhs) {
                $((Value::$kind(a), Value::$kind(b)) => Ok(Value::$kind(match name {
                    "wrappingAdd" => a.wrapping_add(*b),
                    "wrappingSub" => a.wrapping_sub(*b),
                    _ => a.wrapping_mul(*b),
                })),)+
                _ => Err(runtime("wrapping arithmetic requires matching integer operands")),
            }
        }
        /// Count directly on the typed value, as `Int` (never traps).
        pub(super) fn pop_count(name: &str, value: &Value) -> Eval {
            match value {
                $(Value::$kind(a) => Ok(Value::Int(i64::from(match name {
                    "leadingZeros" => a.leading_zeros(),
                    "trailingZeros" => a.trailing_zeros(),
                    _ => a.count_ones(),
                }))),)+
                _ => Err(runtime("bit count requires an integer value")),
            }
        }
    };
}

bitwise_types!(Int(i64), Int8(i8), Int16(i16), Int32(i32), UInt8(u8), UInt16(u16), UInt32(u32), UInt64(u64), Int128(i128), UInt128(u128));

// @sace-calls checked_f32_to_u128
// @sace-calls checked_f64_to_u128
// @sace-calls checked_f32_to_i128
// @sace-calls checked_f64_to_i128
// @sace-calls checked_decimal_to_int
/// `value` cast to integer width `w` (canonical type `name`), `None` exactly where the backends
/// trap: float and `Decimal` sources use the shared `sal_core::numeric` bounds (`UInt128` keeps
/// its full `[0, 2^128)` range, a `Decimal` truncates through the runtime's 64-bit carrier).
fn int_cast(value: &Value, w: IntWidth, name: &str) -> Option<Value> {
    let n = match *value {
        Value::Float32(n) if w == IntWidth::UInt128 => return checked_f32_to_u128(n, w).ok().map(Value::UInt128),
        Value::Float64(n) if w == IntWidth::UInt128 => return checked_f64_to_u128(n, w).ok().map(Value::UInt128),
        Value::Float32(n) => checked_f32_to_i128(n, w).ok(),
        Value::Float64(n) => checked_f64_to_i128(n, w).ok(),
        Value::Decimal(n, scale) => Decimal128::from_scaled(n, scale).and_then(|d| checked_decimal_to_int(d, w)).ok(),
        _ => value.integer(),
    };
    n.and_then(|n| make_int(n, name))
}

// @sace-calls int_cast
#[allow(clippy::cast_possible_truncation, clippy::cast_precision_loss)]
pub(super) fn cast(value: Value, ty: &TypeExpr) -> Eval {
    let name = type_name(ty);
    if name == "UInt128" && matches!(value, Value::UInt128(_)) { return Ok(value); }
    if name == "Int" && matches!(value, Value::PoolHandle { .. }) {
        return Ok(value);
    }
    if let Some(w) = IntWidth::from_type_name(name) {
        return int_cast(&value, w, name).ok_or(SalFault::CastOverflow);
    }
    if name == "Decimal" {
        let decimal = match value {
            Value::Float32(n) => Decimal128::from_f64(f64::from(n)),
            Value::Float64(n) => Decimal128::from_f64(n),
            Value::Decimal(..) => return Ok(value),
            _ => Decimal128::from_scaled(value.integer().ok_or(SalFault::CastOverflow)?, 0),
        };
        return decimal_result(decimal).map_err(|_| SalFault::CastOverflow);
    }
    if matches!(name, "Float32" | "Float") {
        let number = match value {
            Value::Float32(n) => f64::from(n),
            Value::Float64(n) => n,
            Value::Decimal(n, scale) => Decimal128::from_scaled(n, scale)
                .map_err(|_| SalFault::CastOverflow)?
                .to_f64(),
            // Directly from `u128`: `[2^127, 2^128)` has no `i128` carrier.
            Value::UInt128(n) => {
                return Ok(if name == "Float32" { Value::Float32(n as f32) } else { Value::Float64(n as f64) });
            }
            _ => {
                let n = value.integer().ok_or(SalFault::CastOverflow)?;
                return Ok(if name == "Float32" {
                    Value::Float32(n as f32)
                } else {
                    Value::Float64(n as f64)
                });
            }
        };
        return Ok(if name == "Float32" {
            Value::Float32(number as f32)
        } else {
            Value::Float64(number)
        });
    }
    Ok(value)
}

pub(super) fn decimal_builtin(name: &str, args: &[Value]) -> Eval {
    match (name, args) {
        ("decimalFromInt", [Value::Int(n)]) => {
            decimal_result(Decimal128::from_scaled(i128::from(*n), 0))
        }
        ("decimalFromScaled", [Value::Int(n), Value::Int(scale)]) => {
            let scale = u8::try_from(*scale).map_err(|_| SalFault::Overflow)?;
            decimal_result(Decimal128::from_scaled(i128::from(*n), scale))
        }
        ("decimalMantissa", [Value::Decimal(n, _)]) => i64::try_from(*n)
            .map(Value::Int)
            .map_err(|_| SalFault::Overflow),
        ("decimalScale", [Value::Decimal(_, scale)]) => Ok(Value::Int(i64::from(*scale))),
        ("decimalAdd", [left, right]) => numeric(BinOp::Add, left, right),
        ("decimalSub", [left, right]) => numeric(BinOp::Sub, left, right),
        ("decimalMul", [left, right]) => numeric(BinOp::Mul, left, right),
        ("decimalEquals", [left, right]) => numeric(BinOp::Eq, left, right),
        ("decimalLessThan", [left, right]) => numeric(BinOp::Lt, left, right),
        _ => Err(runtime(format!("unbound decimal operation {name}"))),
    }
}
