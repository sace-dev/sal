//! Type-directed generation: exact domain sizes and exhaustive enumeration, boundary-biased
//! random choice tapes, tape decoding, and default seeds.
//!
//! A case is a [`ChoiceTape`]: one raw draw per `Bool`, integer and choice tag, in generation
//! order (parameters left to right, fields in declaration order, a choice's tag before the
//! fields of the selected variant). Decoding is monotone, so a smaller draw is a simpler value:
//!
//! * `Bool`: `draw % 2 == 1`;
//! * unsigned integers: the low `N` bits of the draw;
//! * signed integers: zig-zag over the low `N` bits (`0, -1, 1, -2, 2, ...`);
//! * choices: variant `draw % variants` in declaration order.

use crate::rng::{ChoiceTape, SplitMix64, TapeReader};
use crate::value::PropValue;
use crate::{PropLaw, PropShape};
use sal_mir::mir::prop_shape::prop_fields_words;
use sal_core::numeric::IntWidth;
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;

/// How random integer draws are biased.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GenMode {
    /// Every integer is a boundary value; bools and choices stay uniform.
    Boundary,
    /// 30% boundary values, 30% small values (`|x| < 256`), 40% uniform bits.
    Mixed,
}

/// Mask of the low `bit_width(w)` bits.
fn prop_width_mask(w: IntWidth) -> u64 {
    match w.bit_width() {
        bits @ 1..=63 => (1u64 << bits) - 1,
        _ => u64::MAX,
    }
}

/// The integer a raw draw decodes to (see the module docs).
#[must_use]
pub fn int_from_draw(w: IntWidth, draw: u64) -> i128 {
    let z = draw & prop_width_mask(w);
    if !w.is_signed() {
        return i128::from(z);
    }
    let mag = i128::from(z >> 1);
    if z & 1 == 0 { mag } else { -mag - 1 }
}

/// The raw draw an in-range integer encodes to (inverse of [`int_from_draw`]).
#[must_use]
pub fn draw_from_int(w: IntWidth, v: i128) -> u64 {
    let z = if !w.is_signed() {
        v
    } else if v >= 0 {
        v.saturating_mul(2)
    } else {
        v.saturating_mul(-2).saturating_sub(1)
    };
    u64::try_from(z).unwrap_or(0) & prop_width_mask(w)
}

/// Exact number of distinct values of `shape`, or `None` when it exceeds `u64::MAX`.
#[must_use]
pub fn shape_cardinality(shape: &PropShape) -> Option<u64> {
    let product = |fields: &[(String, PropShape)]| fields.iter().try_fold(1u64, |acc, (_, s)| acc.checked_mul(shape_cardinality(s)?));
    match shape {
        PropShape::Unit => Some(1),
        PropShape::Bool => Some(2),
        PropShape::Int(w) => 1u64.checked_shl(w.bit_width()),
        PropShape::Record { fields, .. } => product(fields),
        PropShape::Choice { variants, .. } => variants.iter().try_fold(0u64, |acc, v| acc.checked_add(product(&v.fields)?)),
        PropShape::Slice(..) => None,
        PropShape::Array(elem, n) => match (shape_cardinality(elem)?, *n) {
            (_, 0) => Some(1),
            (card @ (0 | 1), _) => Some(card),
            (card, n) => card.checked_pow(u32::try_from(n).ok()?),
        },
    }
}

// @sace-calls shape_cardinality
/// Exact size of the joint parameter domain, or `None` when it exceeds `u64::MAX` (such a
/// domain is never enumerated, whatever the exhaustive limit).
#[must_use]
pub fn domain_size(shapes: &[PropShape]) -> Option<u64> {
    shapes.iter().try_fold(1u64, |acc, s| acc.checked_mul(shape_cardinality(s)?))
}

/// Splits `index` into mixed-radix digits over `cards` (the last digit varies fastest).
fn prop_digits(mut index: u64, cards: &[u64]) -> Vec<u64> {
    let mut digits = vec![0u64; cards.len()];
    for (digit, card) in digits.iter_mut().zip(cards).rev() {
        let card = (*card).max(1);
        *digit = index % card;
        index /= card;
    }
    digits
}

// @sace-calls prop_digits
// @sace-calls shape_cardinality
// @sace-calls int_from_draw
/// The `index`-th value of `shape` in enumeration order (index `0` is the simplest value).
#[must_use]
pub fn nth_value(shape: &PropShape, index: u64) -> PropValue {
    let fields_at = |fields: &[(String, PropShape)], index: u64| -> Vec<(String, PropValue)> {
        let cards: Vec<u64> = fields.iter().map(|(_, s)| shape_cardinality(s).unwrap_or(u64::MAX)).collect();
        let digits = prop_digits(index, &cards);
        fields.iter().zip(digits).map(|((n, s), d)| (n.clone(), nth_value(s, d))).collect()
    };
    match shape {
        PropShape::Unit => PropValue::Unit,
        PropShape::Bool => PropValue::Bool(index % 2 == 1),
        PropShape::Int(w) => PropValue::Int(int_from_draw(*w, index), *w),
        PropShape::Record { name, fields } => PropValue::Record(name.clone(), fields_at(fields, index)),
        PropShape::Choice { name, variants } => {
            let mut rest = index;
            for (i, v) in variants.iter().enumerate() {
                let card = v.fields.iter().fold(1u64, |acc, (_, s)| acc.saturating_mul(shape_cardinality(s).unwrap_or(u64::MAX)));
                if rest < card || i + 1 == variants.len() {
                    return PropValue::Choice(name.clone(), v.name.clone(), v.tag, fields_at(&v.fields, rest));
                }
                rest -= card;
            }
            PropValue::Unit
        }
        PropShape::Slice(elem, max_len) => {
            if index == 0 || *max_len == 0 {
                PropValue::Slice(Vec::new())
            } else {
                let span = u64::try_from(*max_len).unwrap_or(1).saturating_add(1);
                let len = usize::try_from(index % span).unwrap_or(0);
                PropValue::Slice((0..len).map(|i| nth_value(elem, index.wrapping_add(u64::try_from(i).unwrap_or(0)))).collect())
            }
        }
        PropShape::Array(elem, n) => {
            let cards = vec![shape_cardinality(elem).unwrap_or(u64::MAX); *n];
            PropValue::Array(prop_digits(index, &cards).into_iter().map(|d| nth_value(elem, d)).collect())
        }
    }
}

// @sace-calls prop_digits
// @sace-calls shape_cardinality
// @sace-calls nth_value
/// The `index`-th combination of parameter values (the last parameter varies fastest).
#[must_use]
pub fn nth_values(shapes: &[PropShape], index: u64) -> Vec<PropValue> {
    let cards: Vec<u64> = shapes.iter().map(|s| shape_cardinality(s).unwrap_or(u64::MAX)).collect();
    shapes.iter().zip(prop_digits(index, &cards)).map(|(s, d)| nth_value(s, d)).collect()
}

/// Boundary integers of a width: `0`, `±1`, `±2`, `MIN`, `MIN + 1`, `MAX`, `MAX - 1`, every
/// power of two `±2^k` and every mask `±(2^k - 1)` in range, ascending (upper-half `UInt128` values use their raw bits).
#[must_use]
pub fn boundary_values(w: IntWidth) -> Vec<i128> {
    let (min, max) = (w.min_val(), w.max_val());
    let mut set: BTreeSet<i128> = [0, 1, -1, 2, -2, min, min + 1, max, max - 1].into_iter().collect();
    for k in 0..w.bit_width().min(127) {
        let p = 1i128 << k;
        set.extend([p, p - 1, -p, 1 - p]);
    }
    let mut values: Vec<_> = set.into_iter().filter(|v| w.in_range(*v)).collect();
    if w == IntWidth::UInt128 {
        values.extend([i128::MIN, i128::MIN + 1, -2, -1]);
    }
    values
}

/// Key boundary picks per integer leaf: `MIN`, `MAX`, `1`, `-1`, and neighbors of the limits.
const PROP_KEY_PICKS: usize = 6;

/// Leaves (`Bool` / integer) that get key-boundary cases of their own; the rest share the
/// cases that set every leaf at once.
const PROP_KEY_LEAVES: usize = 64;

/// Key boundary `pick` of a width (an out-of-range pick, e.g. `-1` unsigned, is `0`).
fn prop_key_int(w: IntWidth, pick: usize) -> i128 {
    if w == IntWidth::UInt128 {
        return match pick {
            1 => u128::MAX.cast_signed(),
            2 => 1,
            3 => (1_u128 << 127).cast_signed(),
            4 => ((1_u128 << 127) + 1).cast_signed(),
            5 => (u128::MAX - 1).cast_signed(),
            _ => 0,
        };
    }
    let v = match pick {
        0 => w.min_val(),
        1 => w.max_val(),
        2 => 1,
        4 => w.min_val() + 1,
        5 => w.max_val() - 1,
        _ => -1,
    };
    if w.in_range(v) { v } else { 0 }
}

// @sace-calls prop_key_int
// @sace-calls prop_fields_words
/// A value of `shape` whose leaves (counted by `leaf`, in generation order) take key boundary
/// `pick` (`true` for a `Bool`): all of them, or only leaf `only` with the others `0` / `false`.
/// A choice takes its widest variant, so its payload leaves are covered too.
fn prop_key_fill(shape: &PropShape, pick: usize, only: Option<usize>, leaf: &mut usize) -> PropValue {
    let mut hit = || {
        let h = only.is_none_or(|k| k == *leaf);
        *leaf += 1;
        h
    };
    match shape {
        PropShape::Unit => PropValue::Unit,
        PropShape::Bool => PropValue::Bool(hit()),
        PropShape::Int(w) => PropValue::Int(if hit() { prop_key_int(*w, pick) } else { 0 }, *w),
        PropShape::Record { name, fields } => {
            PropValue::Record(name.clone(), fields.iter().map(|(n, s)| (n.clone(), prop_key_fill(s, pick, only, leaf))).collect())
        }
        PropShape::Choice { name, variants } => {
            let Some(v) = variants.iter().max_by_key(|v| prop_fields_words(&v.fields)) else { return PropValue::Unit };
            let fields = v.fields.iter().map(|(n, s)| (n.clone(), prop_key_fill(s, pick, only, leaf))).collect();
            PropValue::Choice(name.clone(), v.name.clone(), v.tag, fields)
        }
        PropShape::Array(elem, n) => PropValue::Array((0..*n).map(|_| prop_key_fill(elem, pick, only, leaf)).collect()),
        PropShape::Slice(elem, max_len) => {
            let n = match pick {
                0 => 0,
                1 => (*max_len).min(1),
                2 => (*max_len).min(2),
                _ => (*max_len).min(3),
            };
            PropValue::Slice((0..n).map(|_| prop_key_fill(elem, pick, only, leaf)).collect())
        }
    }
}

// @sace-calls prop_key_fill
/// Number of deterministic key-boundary cases of a parameter list (see [`key_boundary_case`]).
#[must_use]
pub fn key_boundary_count(shapes: &[PropShape]) -> usize {
    let mut leaves = 0usize;
    for s in shapes {
        let _ = prop_key_fill(s, 0, Some(usize::MAX), &mut leaves);
    }
    match leaves {
        0 => 0,
        1 => PROP_KEY_PICKS,
        n => PROP_KEY_PICKS * (1 + n.min(PROP_KEY_LEAVES)),
    }
}

// @sace-calls prop_key_fill
/// The `index`-th deterministic key-boundary case: every leaf at `MIN`, `MAX`, `1`, `-1`
/// together, then each of the first [`PROP_KEY_LEAVES`] leaves alone at each of them (the
/// others `0`), so a law failing only at, say, `Int64::MIN` fails on every seed.
#[must_use]
pub fn key_boundary_case(shapes: &[PropShape], index: usize) -> Vec<PropValue> {
    let (group, pick) = (index / PROP_KEY_PICKS, index % PROP_KEY_PICKS);
    let only = group.checked_sub(1);
    let mut leaf = 0usize;
    shapes.iter().map(|s| prop_key_fill(s, pick, only, &mut leaf)).collect()
}

/// Where draws come from while decoding a case.
enum DrawSource<'r, 't> {
    Tape(TapeReader<'t>),
    Random(&'r mut SplitMix64, GenMode),
}

impl DrawSource<'_, '_> {
    // @sace-calls next_draw
    // @sace-calls below
    fn draw_index(&mut self, n: u64) -> u64 {
        match self {
            Self::Tape(reader) => reader.next_draw() % n.max(1),
            Self::Random(rng, _) => rng.below(n),
        }
    }

    // @sace-calls boundary_values
    // @sace-calls draw_from_int
    // @sace-calls below
    // @sace-calls next_u64
    fn draw_int(&mut self, w: IntWidth) -> i128 {
        let (rng, mode) = match self {
            Self::Tape(reader) if w.bit_width() == 128 => {
                return i128::from(reader.next_draw()) | (i128::from(reader.next_draw()) << 64);
            }
            Self::Tape(reader) => return int_from_draw(w, reader.next_draw()),
            Self::Random(rng, mode) => (rng, *mode),
        };
        let pick = if mode == GenMode::Boundary { 0 } else { rng.below(100) };
        if pick < 30 {
            let bounds = boundary_values(w);
            let len = u64::try_from(bounds.len()).unwrap_or(u64::MAX);
            let i = usize::try_from(rng.below(len)).unwrap_or(0);
            return bounds.get(i).copied().unwrap_or(0);
        }
        if pick < 60 {
            let small = i128::from(rng.below(511)) - 255;
            let v = if w.is_signed() { small } else { small.abs() };
            return v.clamp(w.min_val(), w.max_val());
        }
        if w.bit_width() == 128 {
            i128::from(rng.next_u64()) | (i128::from(rng.next_u64()) << 64)
        } else {
            int_from_draw(w, rng.next_u64())
        }
    }
}

// @sace-calls draw_index
// @sace-calls draw_int
// @sace-calls int_from_draw
/// Decodes one value of `shape` from `src`.
fn prop_draw_value(shape: &PropShape, src: &mut DrawSource<'_, '_>) -> PropValue {
    let fields_of = |fields: &[(String, PropShape)], src: &mut DrawSource<'_, '_>| {
        fields.iter().map(|(n, s)| (n.clone(), prop_draw_value(s, src))).collect::<Vec<_>>()
    };
    match shape {
        PropShape::Unit => PropValue::Unit,
        PropShape::Bool => {
            let d = src.draw_index(2);
            PropValue::Bool(d == 1)
        }
        PropShape::Int(w) => {
            PropValue::Int(src.draw_int(*w), *w)
        }
        PropShape::Record { name, fields } => PropValue::Record(name.clone(), fields_of(fields, src)),
        PropShape::Choice { name, variants } => {
            let d = src.draw_index(u64::try_from(variants.len()).unwrap_or(u64::MAX));
            let Some(v) = usize::try_from(d).ok().and_then(|i| variants.get(i)) else {
                return PropValue::Unit;
            };
            PropValue::Choice(name.clone(), v.name.clone(), v.tag, fields_of(&v.fields, src))
        }
        PropShape::Array(elem, n) => PropValue::Array((0..*n).map(|_| prop_draw_value(elem, src)).collect()),
        PropShape::Slice(elem, max_len) => {
            let cap = u64::try_from(*max_len).unwrap_or(0).saturating_add(1);
            let len = usize::try_from(src.draw_index(cap)).unwrap_or(0);
            PropValue::Slice((0..len).map(|_| prop_draw_value(elem, src)).collect())
        }
    }
}

// @sace-calls prop_draw_value
/// The values a tape decodes to (missing draws read as `0`).
#[must_use]
pub fn decode_tape(shapes: &[PropShape], tape: &ChoiceTape) -> Vec<PropValue> {
    let mut src = DrawSource::Tape(tape.reader());
    shapes.iter().map(|s| prop_draw_value(s, &mut src)).collect()
}

// @sace-calls prop_draw_value
/// A fresh random case: its tape and decoded values.
pub fn random_tape(shapes: &[PropShape], rng: &mut SplitMix64, mode: GenMode) -> (ChoiceTape, Vec<PropValue>) {
    let mut src = DrawSource::Random(rng, mode);
    let values: Vec<_> = shapes.iter().map(|s| prop_draw_value(s, &mut src)).collect();
    (values_to_tape(shapes, &values), values)
}

// @sace-calls draw_from_int
/// The canonical tape of `values` (inverse of [`decode_tape`] for well-formed values).
#[must_use]
pub fn values_to_tape(shapes: &[PropShape], values: &[PropValue]) -> ChoiceTape {
    fn walk(shape: &PropShape, value: &PropValue, tape: &mut ChoiceTape) {
        match (shape, value) {
            (PropShape::Bool, PropValue::Bool(b)) => tape.push(u64::from(*b)),
            (PropShape::Int(w), PropValue::Int(v, _)) if w.bit_width() == 128 => {
                let bits = v.cast_unsigned();
                tape.push(u64::try_from(bits & u128::from(u64::MAX)).unwrap_or_default());
                tape.push(u64::try_from(bits >> 64).unwrap_or_default());
            }
            (PropShape::Int(w), PropValue::Int(v, _)) => tape.push(draw_from_int(*w, *v)),
            (PropShape::Record { fields, .. }, PropValue::Record(_, values)) => {
                fields.iter().zip(values).for_each(|((_, s), (_, v))| walk(s, v, tape));
            }
            (PropShape::Choice { variants, .. }, PropValue::Choice(_, _, tag, values)) => {
                let Some(i) = variants.iter().position(|v| v.tag == *tag) else { return };
                tape.push(u64::try_from(i).unwrap_or(u64::MAX));
                let fields = variants.get(i).map_or(&[][..], |v| v.fields.as_slice());
                fields.iter().zip(values).for_each(|((_, s), (_, v))| walk(s, v, tape));
            }
            (PropShape::Array(elem, _), PropValue::Array(items)) => items.iter().for_each(|v| walk(elem, v, tape)),
            (PropShape::Slice(elem, _), PropValue::Slice(items)) => {
                tape.push(u64::try_from(items.len()).unwrap_or(u64::MAX));
                items.iter().for_each(|v| walk(elem, v, tape));
            }
            _ => {}
        }
    }
    let mut tape = ChoiceTape::new();
    shapes.iter().zip(values).for_each(|(s, v)| walk(s, v, &mut tape));
    tape
}

/// Canonical `name:Type,...` signature of a law's parameters.
#[must_use]
pub fn param_signature(params: &[(String, PropShape)]) -> String {
    params.iter().map(|(n, s)| format!("{n}:{}", s.prop_signature())).collect::<Vec<_>>().join(",")
}

// @sace-calls param_signature
/// Default seed of a law: the first 8 bytes (big-endian) of
/// `SHA-256("<law name>(<param signature>)")`, so runs reproduce without flags and a changed
/// parameter type gets a fresh stream.
#[must_use]
pub fn default_seed(law: &PropLaw<'_>) -> u64 {
    let digest = Sha256::digest(format!("{}({})", law.name, param_signature(law.params)).as_bytes());
    let mut bytes = [0u8; 8];
    for (dst, src) in bytes.iter_mut().zip(digest.iter()) {
        *dst = *src;
    }
    u64::from_be_bytes(bytes)
}
