//! Generated law inputs: [`PropValue`], their flattening into harness words
//! ([`encode_words`] / [`decode_words`], the layout documented on
//! `sal_mir::mir::prop_shape`), and SAL literal printing ([`format_sal_literal`]).

use crate::PropShape;
use sal_mir::mir::MirChoiceOrigin;
use sal_core::numeric::IntWidth;

/// One generated value of a [`PropShape`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PropValue {
    Unit,
    Bool(bool),
    /// Full-width bits for `UInt128` (as in MIR/FIR); other widths store the signed carrier value.
    Int(i128, IntWidth),
    /// MIR record name and its fields in declaration order.
    Record(String, Vec<(String, PropValue)>),
    /// MIR choice name, MIR variant name, variant tag, and the variant's fields.
    Choice(String, String, i64, Vec<(String, PropValue)>),
    Array(Vec<PropValue>),
    Slice(Vec<PropValue>),
}

/// The harness word of an integer (`UInt64` values `>= 2^63` as their bit pattern).
fn prop_int_word(v: i128) -> i64 {
    i64::try_from(v).unwrap_or_else(|_| u64::try_from(v).map_or(0, u64::cast_signed))
}

// @sace-calls prop_encode_value
/// Flattens one value per parameter into harness words, in parameter order.
///
/// A value that does not match its shape (or a missing value) encodes as zero words of the
/// shape's width, so the word count always equals the shapes' total word count.
#[must_use]
pub fn encode_words(shapes: &[PropShape], values: &[PropValue]) -> Vec<i64> {
    let mut out = Vec::new();
    for (i, shape) in shapes.iter().enumerate() {
        prop_encode_value(shape, values.get(i), &mut out);
    }
    out
}

// @sace-calls prop_int_word
fn prop_encode_value(shape: &PropShape, value: Option<&PropValue>, out: &mut Vec<i64>) {
    let start = out.len();
    match (shape, value) {
        (PropShape::Bool, Some(PropValue::Bool(b))) => out.push(i64::from(*b)),
        (PropShape::Int(w), Some(PropValue::Int(v, _))) if w.bit_width() == 128 => {
            out.push(prop_int_word(*v & i128::from(u64::MAX)));
            out.push(prop_int_word(*v >> 64));
        }
        (PropShape::Int(_), Some(PropValue::Int(v, _))) => out.push(prop_int_word(*v)),
        (PropShape::Record { fields, .. }, Some(PropValue::Record(_, values))) => {
            for (i, (_, f)) in fields.iter().enumerate() {
                prop_encode_value(f, values.get(i).map(|(_, v)| v), out);
            }
        }
        (PropShape::Choice { variants, .. }, Some(PropValue::Choice(_, _, tag, values))) => {
            if let Some(variant) = variants.iter().find(|v| v.tag == *tag) {
                out.push(*tag);
                for (i, (_, f)) in variant.fields.iter().enumerate() {
                    prop_encode_value(f, values.get(i).map(|(_, v)| v), out);
                }
            }
        }
        (PropShape::Array(elem, n), Some(PropValue::Array(items))) => {
            for i in 0..*n {
                prop_encode_value(elem, items.get(i), out);
            }
        }
        (PropShape::Slice(elem, max_len), Some(PropValue::Slice(items))) => {
            let len = items.len().min(*max_len);
            out.push(i64::try_from(len).unwrap_or(0));
            for item in items.iter().take(len) {
                prop_encode_value(elem, Some(item), out);
            }
        }
        _ => {}
    }
    let end = start.saturating_add(shape.prop_word_count());
    out.resize(end.max(start), 0);
}

// @sace-calls prop_decode_value
/// Inverse of [`encode_words`]: `None` unless `words` holds exactly one in-range value per
/// shape (valid `Bool` words, in-range integers, and known choice tags).
#[must_use]
pub fn decode_words(shapes: &[PropShape], words: &[i64]) -> Option<Vec<PropValue>> {
    let mut pos = 0usize;
    let values = shapes.iter().map(|s| prop_decode_value(s, words, &mut pos)).collect::<Option<Vec<_>>>()?;
    (pos == words.len()).then_some(values)
}

fn prop_decode_value(shape: &PropShape, words: &[i64], pos: &mut usize) -> Option<PropValue> {
    let next = |pos: &mut usize| {
        let w = words.get(*pos).copied();
        *pos = pos.saturating_add(1);
        w
    };
    match shape {
        PropShape::Unit => Some(PropValue::Unit),
        PropShape::Bool => match next(pos)? {
            0 => Some(PropValue::Bool(false)),
            1 => Some(PropValue::Bool(true)),
            _ => None,
        },
        PropShape::Int(w) => {
            let word = next(pos)?;
            if w.bit_width() == 128 {
                let hi = i128::from(next(pos)?) << 64;
                return Some(PropValue::Int(hi | i128::from(word.cast_unsigned()), *w));
            }
            let v = if *w == IntWidth::UInt64 { i128::from(word.cast_unsigned()) } else { i128::from(word) };
            w.in_range(v).then_some(PropValue::Int(v, *w))
        }
        PropShape::Record { name, fields } => {
            let values = fields
                .iter()
                .map(|(n, f)| Some((n.clone(), prop_decode_value(f, words, pos)?)))
                .collect::<Option<Vec<_>>>()?;
            Some(PropValue::Record(name.clone(), values))
        }
        PropShape::Choice { name, variants } => {
            let tag = next(pos)?;
            let variant = variants.iter().find(|v| v.tag == tag)?;
            let end = pos.saturating_add(shape.prop_payload_words());
            let values = variant
                .fields
                .iter()
                .map(|(n, f)| Some((n.clone(), prop_decode_value(f, words, pos)?)))
                .collect::<Option<Vec<_>>>()?;
            if words.get(*pos..end)?.iter().any(|w| *w != 0) {
                return None;
            }
            *pos = end;
            Some(PropValue::Choice(name.clone(), variant.name.clone(), tag, values))
        }
        PropShape::Slice(elem, max_len) => {
            let len = usize::try_from(next(pos)?).ok().filter(|n| *n <= *max_len)?;
            let mut items = Vec::with_capacity(len);
            for _ in 0..len {
                items.push(prop_decode_value(elem, words, pos)?);
            }
            for _ in len..*max_len {
                let _ = prop_decode_value(elem, words, pos)?;
            }
            Some(PropValue::Slice(items))
        }
        PropShape::Array(elem, n) => {
            (0..*n).map(|_| prop_decode_value(elem, words, pos)).collect::<Option<Vec<_>>>().map(PropValue::Array)
        }
    }
}

// @sace-calls prop_unmangle_decl
/// Source-level name of a MIR record / choice name: the namespace path is dropped
/// (`geo::Point` -> `Point`) and a generic instance keeps its declaration name, unescaped
/// (`Pair_LInt_SBool_R` -> `Pair`, `Auth_uLevel_LInt_R` -> `Auth_Level`, see
/// `sal_mir::mono::mangle`). A user name such as `Auth_Level` is not mangled and kept as is.
fn prop_display_name(mir_name: &str) -> String {
    let base = mir_name.rsplit("::").next().unwrap_or(mir_name);
    prop_unmangle_decl(base).map_or_else(|| base.to_string(), |decl| decl.rsplit("::").next().unwrap_or(&decl).to_string())
}

/// The declaration name of a mangled generic instance `<escaped name>_L<args>_R`, or `None`
/// when `name` is not one (any bare `_` other than the `_u` / `_c` / `_x<6 hex>` escapes
/// before the first `_L`, or no closing `_R`).
fn prop_unmangle_decl(name: &str) -> Option<String> {
    if !name.ends_with("_R") {
        return None;
    }
    let mut out = String::new();
    let mut rest = name;
    loop {
        let i = rest.find('_')?;
        out.push_str(rest.get(..i)?);
        let code = rest.get(i + 1..i + 2)?;
        rest = rest.get(i + 2..)?;
        match code {
            "L" => return (!out.is_empty()).then_some(out),
            "u" => out.push('_'),
            "c" => out.push_str("::"),
            "x" => {
                out.push(char::from_u32(u32::from_str_radix(rest.get(..6)?, 16).ok()?)?);
                rest = rest.get(6..)?;
            }
            _ => return None,
        }
    }
}

/// Source-level name of a variant of MIR choice `choice`: the `<choice>__` prefix of a
/// generic-choice instance variant is dropped (`__sal_opt_Bool__Some` -> `Some`), and so is a
/// namespace path; any other variant name (even one containing `__`) is kept.
fn prop_variant_name<'v>(choice: &str, variant: &'v str) -> &'v str {
    let choice = choice.rsplit("::").next().unwrap_or(choice);
    let base = variant.rsplit("::").next().unwrap_or(variant);
    base.strip_prefix(choice).and_then(|v| v.strip_prefix("__")).filter(|v| !v.is_empty()).unwrap_or(base)
}

// @sace-calls of_variants
/// `true` for variant `variant` of a built-in `Option` / `Result` instance, whose variants take one
/// positional argument (`Some(x)`, `Ok(x)`, `Err(e)`). Classified like `FIR` (see
/// [`MirChoiceOrigin::of_variants`]): a user `choice __sal_opt_custom { A(v: Int) }` keeps named fields.
fn prop_is_builtin_choice(mir_choice: &str, variant: &str) -> bool {
    let (choice, variant) = (mir_choice.rsplit("::").next().unwrap_or(mir_choice), variant.rsplit("::").next().unwrap_or(variant));
    matches!(MirChoiceOrigin::of_variants(choice, [variant]), MirChoiceOrigin::Option | MirChoiceOrigin::Result)
}

// @sace-calls prop_write_literal
/// Formats a value as SAL source that parses (and type-checks) back to the same value:
/// `true`, `-5`, `Rights(builtin: 1, custom: 0)`, `Capability(slot: 64)`, `Secret`,
/// `Some(true)`, `None`, `[1, 2, 3]`.
#[must_use]
pub fn format_sal_literal(value: &PropValue) -> String {
    let mut out = String::new();
    prop_write_literal(value, &mut out);
    out
}

// @sace-calls prop_display_name
// @sace-calls prop_variant_name
// @sace-calls prop_is_builtin_choice
fn prop_write_literal(value: &PropValue, out: &mut String) {
    let named = |fields: &[(String, PropValue)], out: &mut String| {
        for (i, (name, v)) in fields.iter().enumerate() {
            out.push_str(if i == 0 { "" } else { ", " });
            out.push_str(name);
            out.push_str(": ");
            prop_write_literal(v, out);
        }
    };
    match value {
        PropValue::Unit => out.push_str("()"),
        PropValue::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
        PropValue::Int(v, IntWidth::UInt128) => out.push_str(&v.cast_unsigned().to_string()),
        PropValue::Int(v, _) => out.push_str(&v.to_string()),
        PropValue::Record(name, fields) => {
            out.push_str(&prop_display_name(name));
            out.push('(');
            named(fields, out);
            out.push(')');
        }
        PropValue::Choice(choice, variant, _, fields) => {
            out.push_str(prop_variant_name(choice, variant));
            if fields.is_empty() {
                return;
            }
            out.push('(');
            if let (true, [(_, only)]) = (prop_is_builtin_choice(choice, variant), fields.as_slice()) {
                prop_write_literal(only, out);
            } else {
                named(fields, out);
            }
            out.push(')');
        }
        PropValue::Array(items) | PropValue::Slice(items) => {
            out.push('[');
            for (i, v) in items.iter().enumerate() {
                out.push_str(if i == 0 { "" } else { ", " });
                prop_write_literal(v, out);
            }
            out.push(']');
        }
    }
}
