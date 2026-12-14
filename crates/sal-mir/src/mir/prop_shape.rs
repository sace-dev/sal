//! Generatable shapes of `law` parameters, shared by the law harness lowering
//! ([`super::props`]) and the property tester (`sal-prop`).
//!
//! A [`PropShape`] is a fully resolved (monomorphized, namespace- and unit-resolved) law
//! parameter type that a property tester can enumerate and generate: `Unit`, `Bool`, the
//! fixed-width integers, and records / choices / fixed arrays of those.
//!
//! Values travel to a law harness as one flat sequence of `i64` *words*, parameter after
//! parameter ([`PropShape::prop_word_count`] words each):
//!
//! * `Unit`: no word;
//! * `Bool`: one word, `0` or `1`;
//! * `IntN` / `UIntN`: one word holding the value (`UInt64` values `>= 2^63` travel as their
//!   two's-complement bit pattern);
//! * record: its fields in declaration order;
//! * choice: one tag word (the variant's MIR tag), then a payload area of
//!   [`PropShape::prop_payload_words`] words shared by every variant: the selected variant's
//!   fields start at the first payload word and unused trailing words are `0`;
//! * `Array(elem, n)`: the `n` elements in index order.

use super::{MirModule, MirType};
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

/// Maximum nesting depth of a generatable shape.
pub const PROP_SHAPE_MAX_DEPTH: usize = 16;

/// Maximum total input words of one law: larger parameter lists (e.g. `Array<Bool, 2000000>`)
/// are reported as not generatable instead of building a harness and inputs that size.
pub const PROP_MAX_WORDS: usize = 4096;

/// A generatable law parameter type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropShape {
    Unit,
    Bool,
    Int(IntWidth),
    /// MIR record name and its fields in declaration order.
    Record { name: String, fields: Vec<(String, PropShape)> },
    /// MIR choice name and its variants in declaration order.
    Choice { name: String, variants: Vec<PropVariant> },
    Array(Box<PropShape>, usize),
    /// Generated slice backed by a bounded array of at most `max_len` elements.
    Slice(Box<PropShape>, usize),
}

/// One variant of a [`PropShape::Choice`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PropVariant {
    /// MIR variant name (instances of generic choices are `<choice>__<variant>`).
    pub name: String,
    /// MIR tag value (the choice's tag word).
    pub tag: i64,
    pub fields: Vec<(String, PropShape)>,
}

/// Total word count of `fields` (saturating).
#[must_use]
pub fn prop_fields_words(fields: &[(String, PropShape)]) -> usize {
    fields.iter().fold(0usize, |acc, (_, s)| acc.saturating_add(s.prop_word_count()))
}

impl PropShape {
    // @sace-calls prop_fields_words
    // @sace-calls prop_payload_words
    /// Number of `i64` words one value of this shape occupies (saturating).
    #[must_use]
    pub fn prop_word_count(&self) -> usize {
        match self {
            Self::Unit => 0,
            Self::Int(w) if w.bit_width() == 128 => 2,
            Self::Bool | Self::Int(_) => 1,
            Self::Record { fields, .. } => prop_fields_words(fields),
            Self::Choice { .. } => self.prop_payload_words().saturating_add(1),
            Self::Array(elem, n) => elem.prop_word_count().saturating_mul(*n),
            Self::Slice(elem, max_len) => 1usize.saturating_add(elem.prop_word_count().saturating_mul(*max_len)),
        }
    }

    // @sace-calls prop_fields_words
    /// Payload words of a choice (the widest variant); `0` for every other shape.
    #[must_use]
    pub fn prop_payload_words(&self) -> usize {
        match self {
            Self::Choice { variants, .. } => variants.iter().map(|v| prop_fields_words(&v.fields)).max().unwrap_or(0),
            _ => 0,
        }
    }

    // @sace-calls prop_write_signature
    /// Canonical, stable text of the shape (used to derive default property-test seeds).
    #[must_use]
    pub fn prop_signature(&self) -> String {
        let mut out = String::new();
        self.prop_write_signature(&mut out);
        out
    }

    fn prop_write_signature(&self, out: &mut String) {
        let fields_sig = |out: &mut String, fields: &[(String, PropShape)]| {
            for (i, (name, shape)) in fields.iter().enumerate() {
                out.push_str(if i == 0 { "" } else { "," });
                out.push_str(name);
                out.push(':');
                shape.prop_write_signature(out);
            }
        };
        match self {
            Self::Unit => out.push_str("Unit"),
            Self::Bool => out.push_str("Bool"),
            Self::Int(w) => {
                let _ = write!(out, "{w:?}");
            }
            Self::Record { name, fields } => {
                let _ = write!(out, "{name}{{");
                fields_sig(out, fields);
                out.push('}');
            }
            Self::Choice { name, variants } => {
                let _ = write!(out, "{name}[");
                for (i, v) in variants.iter().enumerate() {
                    let _ = write!(out, "{}{}#{}(", if i == 0 { "" } else { "|" }, v.name, v.tag);
                    fields_sig(out, &v.fields);
                    out.push(')');
                }
                out.push(']');
            }
            Self::Array(elem, n) => {
                out.push('[');
                elem.prop_write_signature(out);
                let _ = write!(out, ";{n}]");
            }
            Self::Slice(elem, max_len) => {
                out.push_str("Slice<");
                elem.prop_write_signature(out);
                let _ = write!(out, ";{max_len}>");
            }
        }
    }

    // @sace-calls prop_shape_at
    /// The shape of a law parameter of MIR type `ty`, or a reason it cannot be generated.
    ///
    /// # Errors
    /// Returns a human-readable reason for floats, decimals, strings, handles, views, `Own`
    /// boxes, unknown records / choices, and shapes nested deeper than [`PROP_SHAPE_MAX_DEPTH`].
    pub fn prop_shape_of_mir(ty: &MirType, mir: &MirModule) -> Result<Self, String> {
        prop_shape_at(ty, mir, 0)
    }
}

// @sace-calls prop_type_label
fn prop_shape_at(ty: &MirType, mir: &MirModule, depth: usize) -> Result<PropShape, String> {
    if depth > PROP_SHAPE_MAX_DEPTH {
        return Err(format!("`{}` nests deeper than {PROP_SHAPE_MAX_DEPTH} levels", prop_type_label(ty)));
    }
    let fields_of = |fields: &[super::MirField]| -> Result<Vec<(String, PropShape)>, String> {
        fields.iter().map(|f| Ok((f.name.clone(), prop_shape_at(&f.ty, mir, depth + 1)?))).collect()
    };
    match ty {
        MirType::Unit => Ok(PropShape::Unit),
        MirType::Bool => Ok(PropShape::Bool),
        MirType::Int(w) => Ok(PropShape::Int(*w)),
        MirType::Record(name) => {
            let rec = mir.records.get(name).ok_or_else(|| format!("unknown record `{name}`"))?;
            Ok(PropShape::Record { name: name.clone(), fields: fields_of(&rec.fields)? })
        }
        MirType::Choice(name) => {
            let choice = mir.choices.get(name).ok_or_else(|| format!("unknown choice `{name}`"))?;
            let variants = choice
                .variants
                .iter()
                .map(|v| Ok(PropVariant { name: v.name.clone(), tag: v.tag, fields: fields_of(&v.fields)? }))
                .collect::<Result<Vec<_>, String>>()?;
            if variants.is_empty() {
                return Err(format!("choice `{name}` has no variants"));
            }
            Ok(PropShape::Choice { name: name.clone(), variants })
        }
        MirType::Array(elem, n) => Ok(PropShape::Array(Box::new(prop_shape_at(elem, mir, depth + 1)?), *n)),
        MirType::Slice(elem) => {
            if matches!(**elem, MirType::Slice(_)) {
                return Err(format!("`{}` nested slices cannot be generated", prop_type_label(ty)));
            }
            let inner = prop_shape_at(elem, mir, depth + 1)?;
            let ew = inner.prop_word_count();
            let max_len = 64usize.checked_div(ew).map_or(16, |n| n.clamp(4, 16));
            Ok(PropShape::Slice(Box::new(inner), max_len))
        }
        other => Err(format!("`{}` values cannot be generated", prop_type_label(other))),
    }
}

/// Short user-facing name of a MIR type in diagnostics.
fn prop_type_label(ty: &MirType) -> String {
    match ty {
        MirType::Int(w) => format!("{w:?}"),
        MirType::Float32 => "Float32".to_string(),
        MirType::Float64 => "Float64".to_string(),
        MirType::Decimal => "Decimal".to_string(),
        MirType::Bool => "Bool".to_string(),
        MirType::String => "String".to_string(),
        MirType::Bytes => "Bytes".to_string(),
        MirType::Handle => "runtime handle".to_string(),
        MirType::Unit => "Unit".to_string(),
        MirType::Record(n) | MirType::Choice(n) | MirType::Container(n, _) => n.clone(),
        MirType::Array(elem, n) => format!("Array<{}, {n}>", prop_type_label(elem)),
        MirType::Own(inner) => format!("Own<{}>", prop_type_label(inner)),
        MirType::Slice(inner) => format!("Slice<{}>", prop_type_label(inner)),
        MirType::StrSlice => "StrSlice".to_string(),
    }
}
