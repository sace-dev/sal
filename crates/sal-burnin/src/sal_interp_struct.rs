//! Structural ordering and hashing. Records compare and hash their fields in declaration
//! order; choices their variant index, then payload (`None < Some`, `Ok < Err`); strings
//! and bytes bytewise; arrays lexicographically; `Own` boxes are transparent.
//!
//! `hash(x)` folds this word stream with the runtime's `sal_rt_hash_mix` from
//! `sal_rt_hash_init()`: integers as `i64` words (unsigned zero-extended), `Bool` as 0/1,
//! `String` / `Bytes` / `StrSlice` as `[len, byte...]`, a normalized `Decimal` as
//! `[mantissa_lo, mantissa_hi, scale]`, arrays as their elements, records as their fields,
//! choices as `[variant_index, payload...]`.

use super::super::Interpreter;
use crate::sal_interp::ops::numeric;
use crate::sal_interp::{Eval, Value, runtime};
use sal_core::{BinOp, Item};
use std::cmp::Ordering;

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const GOLDEN_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;

/// `sal_rt_hash_mix`: FNV-style fold followed by the SplitMix64 finalizer.
fn hash_mix(acc: u64, word: i64) -> u64 {
    let mut z = acc.wrapping_mul(FNV_PRIME) ^ word.cast_unsigned().wrapping_add(GOLDEN_GAMMA);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The `i64` word of an integer of any width (unsigned values zero-extend).
fn int_word(n: i128) -> i64 {
    i64::try_from(n).unwrap_or_else(|_| u64::try_from(n).map_or(0, u64::cast_signed))
}

fn byte_words(bytes: &[u8], out: &mut Vec<i64>) {
    out.push(int_word(i128::try_from(bytes.len()).unwrap_or(i128::MAX)));
    out.extend(bytes.iter().map(|b| i64::from(*b)));
}

/// Decimal words after stripping trailing zeros, so `1.0` and `1.00` hash alike.
fn decimal_words(mut mantissa: i128, mut scale: u8, out: &mut Vec<i64>) {
    while scale > 0 && mantissa % 10 == 0 {
        mantissa /= 10;
        scale -= 1;
    }
    let bits = mantissa.cast_unsigned();
    let low = u64::try_from(bits & u128::from(u64::MAX)).unwrap_or(0);
    let high = u64::try_from(bits >> 64).unwrap_or(0);
    out.extend([low.cast_signed(), high.cast_signed(), i64::from(scale)]);
}

impl<'a> Interpreter<'a> {
    fn record_field_order(&self, name: &str) -> Option<Vec<&'a str>> {
        self.module.items.iter().find_map(|item| match item {
            Item::Record(record) if record.name == name => {
                Some(record.fields.iter().map(|f| f.name.as_str()).collect())
            }
            _ => None,
        })
    }

    fn variant_index(&self, choice: &str, variant: &str) -> usize {
        match (choice, variant) {
            ("Option", "None") | ("Result", "Ok") => 0,
            ("Option", "Some") | ("Result", "Err") => 1,
            _ => self
                .module
                .items
                .iter()
                .find_map(|item| match item {
                    Item::Choice(c) if c.name == choice => c.variants.iter().position(|v| v.name == variant),
                    _ => None,
                })
                .unwrap_or(0),
        }
    }

    /// `<` / `<=` / `>` / `>=` on non-numeric operands (records, choices, strings, ...);
    /// `None` leaves numeric operands to the arithmetic comparison.
    // @sace-calls ordering
    pub(super) fn structural_order(&self, op: BinOp, left: &Value, right: &Value) -> Eval<Option<Value>> {
        let numeric_operand = left.ordered_integer().is_some()
            || matches!(left, Value::Float32(_) | Value::Float64(_) | Value::Decimal(..));
        if numeric_operand || !matches!(op, BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge) {
            return Ok(None);
        }
        let ord = self.ordering(left, right)?;
        Ok(Some(Value::Bool(match op {
            BinOp::Lt => ord.is_lt(),
            BinOp::Le => ord.is_le(),
            BinOp::Gt => ord.is_gt(),
            _ => ord.is_ge(),
        })))
    }

    /// Structural ordering, walking pairs with an explicit stack (deep `Own` chains are
    /// fine): the first unequal pair in traversal order decides.
    // @sace-calls get
    // @sace-calls bytes_contents
    // @sace-calls record_field_order
    // @sace-calls variant_index
    // @sace-calls numeric
    fn ordering(&self, left: &Value, right: &Value) -> Eval<Ordering> {
        let mut stack = vec![Step::Pair(left, right)];
        while let Some(step) = stack.pop() {
            let ord = match step {
                Step::Fixed(ord) => ord,
                Step::Pair(left, right) => match (left, right) {
                    (Value::Own(a), b) => {
                        stack.push(Step::Pair(a.get(), b));
                        Ordering::Equal
                    }
                    (a, Value::Own(b)) => {
                        stack.push(Step::Pair(a, b.get()));
                        Ordering::Equal
                    }
                    (Value::Unit, Value::Unit) => Ordering::Equal,
                    (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
                    (Value::String(a), Value::String(b)) => a.as_bytes().cmp(b.as_bytes()),
                    (Value::StrSlice(a), Value::StrSlice(b)) => a.cmp(b),
                    (Value::BytesHandle(a), Value::BytesHandle(b)) => {
                        self.heap.bytes_contents(*a).cmp(&self.heap.bytes_contents(*b))
                    }
                    (Value::List(a), Value::List(b)) => {
                        stack.push(Step::Fixed(a.len().cmp(&b.len())));
                        stack.extend(a.iter().zip(b).rev().map(|(x, y)| Step::Pair(x, y)));
                        Ordering::Equal
                    }
                    (Value::Record(name, a), Value::Record(_, b)) => {
                        let order = self.record_field_order(name).ok_or_else(|| runtime("unknown record"))?;
                        let pairs = order.iter().rev().filter_map(|f| a.get(*f).zip(b.get(*f)));
                        stack.extend(pairs.map(|(x, y)| Step::Pair(x, y)));
                        Ordering::Equal
                    }
                    (Value::Choice(choice, va, a), Value::Choice(_, vb, b)) => {
                        let ord = self.variant_index(choice, va).cmp(&self.variant_index(choice, vb));
                        stack.extend(a.iter().zip(b).rev().map(|(x, y)| Step::Pair(x, y)));
                        ord
                    }
                    _ => {
                        let holds = |op| matches!(numeric(op, left, right), Ok(Value::Bool(true)));
                        if holds(BinOp::Lt) {
                            Ordering::Less
                        } else if holds(BinOp::Eq) {
                            Ordering::Equal
                        } else {
                            Ordering::Greater
                        }
                    }
                },
            };
            if ord.is_ne() {
                return Ok(ord);
            }
        }
        Ok(Ordering::Equal)
    }

    /// `hash(x)`: the structural word stream folded with `sal_rt_hash_mix`.
    // @sace-calls hash_words
    // @sace-calls hash_mix
    pub(super) fn hash_value(&self, value: &Value) -> Eval<u64> {
        let mut words = Vec::new();
        self.hash_words(value, &mut words)?;
        Ok(words.into_iter().fold(FNV_OFFSET_BASIS, hash_mix))
    }

    /// The structural word stream in pre-order, walked with an explicit stack.
    // @sace-calls int_word
    // @sace-calls byte_words
    // @sace-calls decimal_words
    // @sace-calls record_field_order
    // @sace-calls variant_index
    // @sace-calls get
    fn hash_words(&self, root: &Value, out: &mut Vec<i64>) -> Eval<()> {
        let mut stack = vec![root];
        while let Some(value) = stack.pop() {
            match value {
                Value::Unit => {}
                Value::Bool(b) => out.push(i64::from(*b)),
                Value::Float32(f) => out.push(i64::from(f.to_bits())),
                Value::Float64(f) => out.push(f.to_bits().cast_signed()),
                Value::Decimal(mantissa, scale) => decimal_words(*mantissa, *scale, out),
                Value::String(text) => byte_words(text.as_bytes(), out),
                Value::StrSlice(bytes) => byte_words(bytes, out),
                Value::BytesHandle(handle) => byte_words(&self.heap.bytes_contents(*handle), out),
                Value::Secret(inner) => stack.push(inner),
                Value::Own(own) => stack.push(own.get()),
                Value::List(items) => stack.extend(items.iter().rev()),
                Value::Map(fields) => stack.extend(fields.values().rev()),
                Value::Record(name, fields) => {
                    let order = self.record_field_order(name).ok_or_else(|| runtime("unknown record"))?;
                    stack.extend(order.iter().rev().filter_map(|f| fields.get(*f)));
                }
                Value::Choice(choice, variant, payload) => {
                    out.push(int_word(i128::try_from(self.variant_index(choice, variant)).unwrap_or(0)));
                    stack.extend(payload.iter().rev());
                }
                _ => out.push(int_word(value.integer().ok_or_else(|| runtime("unhashable value"))?)),
            }
        }
        Ok(())
    }
}

/// One pending step of a structural comparison.
enum Step<'v> {
    Pair(&'v Value, &'v Value),
    Fixed(Ordering),
}
