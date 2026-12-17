//! A ground evaluator for the SMT-LIB subset the encoders emit (Booleans, fixed-width
//! bit-vectors with the exact SMT-LIB semantics, integers, and arrays). It decodes solver model
//! values and powers the differential encoder check: an encoding evaluated on concrete inputs
//! must agree with the `FIR` reference interpreter.

use super::sexpr::{Sx, parse_sx};
use std::collections::BTreeMap;

/// A ground SMT value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TVal {
    Bool(bool),
    /// Unsigned value and bit width.
    Bv(u128, u32),
    Int(i128),
    /// An integer numeral beyond `i128` (only read from models: exact `Decimal` values).
    Big(String),
    Arr { default: Box<TVal>, entries: BTreeMap<i128, TVal> },
}

/// Bitmask with the low `w` bits set (`u128::MAX` for `w >= 128`).
#[must_use]
pub const fn tv_mask(w: u32) -> u128 {
    if w >= 128 { u128::MAX } else { (1u128 << w) - 1 }
}

/// The signed value of a `w`-bit pattern.
#[must_use]
pub const fn tv_signed(v: u128, w: u32) -> i128 {
    if w < 128 && v >> (w - 1) & 1 == 1 { v.cast_signed() - (1i128 << w) } else { v.cast_signed() }
}

/// The `w`-bit pattern of `v`.
#[must_use]
pub const fn tv_bits(v: i128, w: u32) -> u128 {
    v.cast_unsigned() & tv_mask(w)
}

/// Value of an atom: literal or bound name.
fn tv_atom(a: &str, env: &BTreeMap<String, TVal>) -> Result<TVal, String> {
    if let Some(b) = a.strip_prefix("#b") {
        return u128::from_str_radix(b, 2).map(|v| TVal::Bv(v, u32::try_from(b.len()).unwrap_or(0))).map_err(|e| e.to_string());
    }
    if let Some(h) = a.strip_prefix("#x") {
        return u128::from_str_radix(h, 16).map(|v| TVal::Bv(v, u32::try_from(h.len() * 4).unwrap_or(0))).map_err(|e| e.to_string());
    }
    match a {
        "true" => Ok(TVal::Bool(true)),
        "false" => Ok(TVal::Bool(false)),
        _ if !a.is_empty() && a.bytes().all(|b| b.is_ascii_digit()) => Ok(a.parse::<i128>().map_or_else(|_| TVal::Big(a.to_string()), TVal::Int)),
        _ => env.get(a).cloned().ok_or_else(|| format!("free constant `{a}`")),
    }
}

fn tv_bool(v: &TVal) -> Result<bool, String> {
    if let TVal::Bool(b) = v { Ok(*b) } else { Err(format!("expected Bool, got {v:?}")) }
}

fn tv_bv(v: &TVal) -> Result<(u128, u32), String> {
    if let TVal::Bv(x, w) = v { Ok((*x, *w)) } else { Err(format!("expected a bit-vector, got {v:?}")) }
}

fn tv_int(v: &TVal) -> Result<i128, String> {
    if let TVal::Int(x) = v { Ok(*x) } else { Err(format!("expected Int, got {v:?}")) }
}

/// The array key of an index value.
fn tv_key(v: &TVal) -> Result<i128, String> {
    match v {
        TVal::Int(i) => Ok(*i),
        TVal::Bv(x, w) => Ok(tv_signed(*x, *w)),
        other => Err(format!("bad array index {other:?}")),
    }
}

/// `(_ op k) x` indexed operators.
fn tv_indexed(op: &[Sx], x: &TVal) -> Result<TVal, String> {
    let name = op.get(1).and_then(Sx::atom).unwrap_or("");
    let num = |i: usize| op.get(i).and_then(Sx::atom).and_then(|a| a.parse::<u32>().ok()).ok_or_else(|| format!("bad index of {name}"));
    let (v, w) = tv_bv(x)?;
    match name {
        "zero_extend" => Ok(TVal::Bv(v, w + num(2)?)),
        "sign_extend" => {
            let k = num(2)?;
            Ok(TVal::Bv(tv_bits(tv_signed(v, w), w + k), w + k))
        }
        "extract" => {
            let (hi, lo) = (num(2)?, num(3)?);
            Ok(TVal::Bv((v >> lo) & tv_mask(hi - lo + 1), hi - lo + 1))
        }
        other => Err(format!("unsupported indexed operator {other}")),
    }
}

/// Unsigned division / remainder with the SMT-LIB conventions for a zero divisor.
#[allow(clippy::many_single_char_names)]
const fn tv_udiv(a: u128, b: u128, w: u32) -> (u128, u128) {
    match (a.checked_div(b), a.checked_rem(b)) {
        (Some(q), Some(r)) => (q, r),
        _ => (tv_mask(w), a),
    }
}

// @sace-calls tv_udiv
/// A bit-vector binary operator (`None` if `op` is not one).
#[allow(clippy::many_single_char_names)]
fn tv_bvop(op: &str, a: u128, b: u128, w: u32) -> Option<TVal> {
    let m = tv_mask(w);
    let neg = |x: u128| x.wrapping_neg() & m;
    let msb = |x: u128| x >> (w - 1) & 1 == 1;
    let bv = |x: u128| Some(TVal::Bv(x & m, w));
    let bo = |x: bool| Some(TVal::Bool(x));
    let (sa, sb) = (tv_signed(a, w), tv_signed(b, w));
    match op {
        "bvadd" => bv(a.wrapping_add(b)),
        "bvsub" => bv(a.wrapping_sub(b)),
        "bvmul" => bv(a.wrapping_mul(b)),
        "bvand" => bv(a & b),
        "bvor" => bv(a | b),
        "bvxor" => bv(a ^ b),
        "bvudiv" => bv(tv_udiv(a, b, w).0),
        "bvurem" => bv(tv_udiv(a, b, w).1),
        "bvsdiv" => {
            let (ua, ub) = (if msb(a) { neg(a) } else { a }, if msb(b) { neg(b) } else { b });
            let q = tv_udiv(ua, ub, w).0;
            bv(if msb(a) == msb(b) { q } else { neg(q) })
        }
        "bvsrem" => {
            let (ua, ub) = (if msb(a) { neg(a) } else { a }, if msb(b) { neg(b) } else { b });
            let r = tv_udiv(ua, ub, w).1;
            bv(if msb(a) { neg(r) } else { r })
        }
        "bvsmod" => {
            let (ua, ub) = (if msb(a) { neg(a) } else { a }, if msb(b) { neg(b) } else { b });
            let u = tv_udiv(ua, ub, w).1;
            bv(match (u == 0, msb(a), msb(b)) {
                (true, _, _) | (false, false, false) => u,
                (false, true, false) => neg(u).wrapping_add(b),
                (false, false, true) => u.wrapping_add(b),
                (false, true, true) => neg(u),
            })
        }
        "bvshl" => bv(if b >= u128::from(w) { 0 } else { a << b }),
        "bvlshr" => bv(if b >= u128::from(w) { 0 } else { a >> b }),
        "bvashr" => bv(if b >= u128::from(w) { if msb(a) { m } else { 0 } } else { tv_bits(sa >> b, w) }),
        "bvult" => bo(a < b),
        "bvule" => bo(a <= b),
        "bvugt" => bo(a > b),
        "bvuge" => bo(a >= b),
        "bvslt" => bo(sa < sb),
        "bvsle" => bo(sa <= sb),
        "bvsgt" => bo(sa > sb),
        "bvsge" => bo(sa >= sb),
        _ => None,
    }
}

// @sace-calls parse
// @sace-calls tv_atom
// @sace-calls tv_bool
// @sace-calls tv_bv
// @sace-calls tv_int
// @sace-calls tv_key
// @sace-calls tv_indexed
/// Most instances a bounded `forall` may expand to.
const TV_FORALL_MAX: i128 = 4096;

// @sace-calls tv_eval
// @sace-calls tv_int
// @sace-calls tv_bool
/// A bounded `(forall ((k Int)) (=> (and (<= 0 k) (< k n)) body))` (sequence equality),
/// expanded over `k in 0..n`.
fn tv_forall(args: &[Sx], env: &BTreeMap<String, TVal>) -> Result<TVal, String> {
    let shape = || "unbounded `forall`".to_string();
    let [Sx::List(binders), Sx::List(imp)] = args else { return Err(shape()) };
    let [Sx::List(binder)] = binders.as_slice() else { return Err(shape()) };
    let (Some(Sx::Atom(k)), [Sx::Atom(arrow), Sx::List(guard), body]) = (binder.first(), imp.as_slice()) else { return Err(shape()) };
    let [Sx::Atom(and), Sx::List(lo), Sx::List(hi)] = guard.as_slice() else { return Err(shape()) };
    let is = |t: &[Sx], want: [&str; 2]| matches!(t, [Sx::Atom(o), Sx::Atom(a), _] if o == want[0] && a == want[1]);
    let lo_ok = matches!(lo.as_slice(), [Sx::Atom(o), Sx::Atom(z), Sx::Atom(v)] if o == "<=" && z == "0" && v == k);
    if arrow != "=>" || and != "and" || !lo_ok || !is(hi, ["<", k]) {
        return Err(shape());
    }
    let n = tv_int(&tv_eval(hi.get(2).ok_or_else(shape)?, env)?)?;
    if n > TV_FORALL_MAX {
        return Err(format!("`forall` over {n} instances"));
    }
    let mut scope = env.clone();
    for i in 0..n.max(0) {
        scope.insert(k.clone(), TVal::Int(i));
        if !tv_bool(&tv_eval(body, &scope)?)? {
            return Ok(TVal::Bool(false));
        }
    }
    Ok(TVal::Bool(true))
}

// @sace-calls tv_bvop
// @sace-calls tv_forall
/// Evaluates a ground term.
///
/// # Errors
/// A free constant, an ill-sorted operand, or an unsupported operator.
#[allow(clippy::many_single_char_names)]
pub fn tv_eval(sx: &Sx, env: &BTreeMap<String, TVal>) -> Result<TVal, String> {
    let list = match sx {
        Sx::Atom(a) => return tv_atom(a, env),
        Sx::List(l) => l,
    };
    if let [Sx::Atom(u), Sx::Atom(n), Sx::Atom(w)] = list.as_slice()
        && u == "_"
        && let Some(n) = n.strip_prefix("bv")
    {
        let w: u32 = w.parse().map_err(|_| "bad width")?;
        return Ok(TVal::Bv(n.parse::<u128>().map_err(|e| e.to_string())? & tv_mask(w), w));
    }
    let (head, args) = list.split_first().ok_or("empty application")?;
    if let Sx::List(op) = head {
        let x = tv_eval(args.first().ok_or("missing operand")?, env)?;
        return match op.first().and_then(Sx::atom) {
            Some("as") => Ok(TVal::Arr { default: Box::new(x), entries: BTreeMap::new() }),
            _ => tv_indexed(op, &x),
        };
    }
    let op = head.atom().ok_or("bad operator")?;
    if op == "forall" {
        return tv_forall(args, env);
    }
    if op == "ite" {
        let [c, a, b] = args else { return Err("ite arity".into()) };
        return if tv_bool(&tv_eval(c, env)?)? { tv_eval(a, env) } else { tv_eval(b, env) };
    }
    let vs: Vec<TVal> = args.iter().map(|a| tv_eval(a, env)).collect::<Result<_, _>>()?;
    let bools = || vs.iter().map(tv_bool).collect::<Result<Vec<bool>, String>>();
    let ints = || vs.iter().map(tv_int).collect::<Result<Vec<i128>, String>>();
    match (op, vs.as_slice()) {
        ("and", _) => Ok(TVal::Bool(bools()?.into_iter().all(|b| b))),
        ("or", _) => Ok(TVal::Bool(bools()?.into_iter().any(|b| b))),
        ("not", [a]) => Ok(TVal::Bool(!tv_bool(a)?)),
        ("=>", [a, b]) => Ok(TVal::Bool(!tv_bool(a)? || tv_bool(b)?)),
        ("=", [a, b]) => Ok(TVal::Bool(a == b)),
        ("distinct", [a, b]) => Ok(TVal::Bool(a != b)),
        ("bvneg", [a]) => {
            let (x, w) = tv_bv(a)?;
            Ok(TVal::Bv(x.wrapping_neg() & tv_mask(w), w))
        }
        ("bvnot", [a]) => {
            let (x, w) = tv_bv(a)?;
            Ok(TVal::Bv(!x & tv_mask(w), w))
        }
        ("select", [TVal::Arr { default, entries }, i]) => Ok(entries.get(&tv_key(i)?).cloned().unwrap_or_else(|| (**default).clone())),
        ("store", [TVal::Arr { default, entries }, i, v]) => {
            let mut entries = entries.clone();
            entries.insert(tv_key(i)?, v.clone());
            Ok(TVal::Arr { default: default.clone(), entries })
        }
        ("+", _) => ints()?.into_iter().try_fold(0i128, i128::checked_add).map(TVal::Int).ok_or_else(|| "integer overflow".into()),
        ("-", [TVal::Big(d)]) => Ok(TVal::Big(format!("-{d}"))),
        ("-", [a]) => Ok(TVal::Int(tv_int(a)?.checked_neg().ok_or("integer overflow")?)),
        ("-", [a, b]) => Ok(TVal::Int(tv_int(a)?.checked_sub(tv_int(b)?).ok_or("integer overflow")?)),
        ("*", [a, b]) => Ok(TVal::Int(tv_int(a)?.checked_mul(tv_int(b)?).ok_or("integer overflow")?)),
        ("div", [a, b]) => Ok(TVal::Int(tv_int(a)?.checked_div_euclid(tv_int(b)?).ok_or("integer division by zero")?)),
        ("mod", [a, b]) => Ok(TVal::Int(tv_int(a)?.checked_rem_euclid(tv_int(b)?).ok_or("integer division by zero")?)),
        ("<", [a, b]) => Ok(TVal::Bool(tv_int(a)? < tv_int(b)?)),
        ("<=", [a, b]) => Ok(TVal::Bool(tv_int(a)? <= tv_int(b)?)),
        (">", [a, b]) => Ok(TVal::Bool(tv_int(a)? > tv_int(b)?)),
        (">=", [a, b]) => Ok(TVal::Bool(tv_int(a)? >= tv_int(b)?)),
        (op, [a, b]) => {
            let ((x, w), (y, _)) = (tv_bv(a)?, tv_bv(b)?);
            tv_bvop(op, x, y, w).ok_or_else(|| format!("unsupported operator {op}"))
        }
        (op, _) => Err(format!("unsupported operator {op} / arity")),
    }
}

/// Evaluates a query script (declarations, definitions, assertions) under `assign` (every
/// declared constant): `true` when every assertion holds.
///
/// # Errors
/// An unassigned constant or a term [`tv_eval`] rejects.
// @sace-calls parse_sx
// @sace-calls tv_eval
pub fn eval_script(script: &str, assign: &BTreeMap<String, TVal>) -> Result<bool, String> {
    let mut env = assign.clone();
    let mut all = true;
    for cmd in parse_sx(script)? {
        let items = cmd.list().ok_or("bad command")?;
        match (cmd.head(), items) {
            (Some("declare-const"), [_, Sx::Atom(n), _]) => {
                if !env.contains_key(n) {
                    return Err(format!("free constant `{n}`"));
                }
            }
            (Some("define-fun"), [_, Sx::Atom(n), _, _, body]) => {
                let v = tv_eval(body, &env)?;
                env.insert(n.clone(), v);
            }
            (Some("assert"), [_, t]) => all &= tv_bool(&tv_eval(t, &env)?)?,
            _ => return Err(format!("unsupported command {cmd:?}")),
        }
    }
    Ok(all)
}
