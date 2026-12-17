//! SAL types that ITF replay can build and observe ([`Shape`]), and ITF values written as SAL
//! literals of a shape (the nondeterministic picks passed to init / action functions).

use super::parse::ItfValue;
use sal_core::Module;
use sal_core::ast::{ChoiceDecl, ChoiceVariant, Field, Item, RecordDecl, TypeExpr, qualify};
use sal_core::qualify_idempotent;
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Deepest replayable type nesting (recursive types are rejected).
const MAX_TYPE_DEPTH: usize = 24;

/// A replayable SAL type.
#[derive(Debug, Clone)]
pub(crate) enum Shape {
    /// An integer type (units and aliases resolved) with its inclusive range.
    Int { ty: String, min: i128, max: i128 },
    Bool,
    Str,
    Record { name: String, fields: Vec<(String, Self)> },
    /// Variants in declaration order (unqualified tags, as ITF spells them), each with its
    /// named payload fields; `scope` is the namespace prefix (`Bank::`, or empty) that spells a
    /// variant from the root namespace.
    Choice { scope: String, variants: Vec<(String, Vec<(String, Self)>)> },
    Array { elem: Box<Self>, len: usize },
}

impl Shape {
    /// `true` for integers an `Int64` cannot hold, observed by equality instead of value.
    pub(crate) fn is_wide_int(&self) -> bool {
        matches!(self, Self::Int { min, max, .. } if *min < i128::from(i64::MIN) || *max > i128::from(i64::MAX))
    }
}

/// Inclusive range of a built-in integer type.
fn int_range(name: &str) -> Option<(i128, i128)> {
    let signed = |bits: u32| (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1);
    let unsigned = |bits: u32| (0, (1i128 << bits) - 1);
    Some(match name {
        "Int" | "Int64" => signed(64),
        "Int8" => signed(8),
        "Int16" => signed(16),
        "Int32" => signed(32),
        "Int128" => (i128::MIN, i128::MAX),
        "UInt8" => unsigned(8),
        "UInt16" => unsigned(16),
        "UInt32" => unsigned(32),
        "UInt64" => unsigned(64),
        "UInt128" => (0, i128::MAX),
        _ => return None,
    })
}

/// The record, choice, unit and alias declarations of a checked module, by declared and
/// qualified name (the checker already qualifies names declared in a `namespace`).
pub(crate) struct Types<'m> {
    records: BTreeMap<String, &'m RecordDecl>,
    choices: BTreeMap<String, &'m ChoiceDecl>,
    aliases: BTreeMap<String, &'m TypeExpr>,
}

impl<'m> Types<'m> {
    // @sace-calls qualify_idempotent
    pub(crate) fn new(module: &'m Module) -> Self {
        let mut types = Self { records: BTreeMap::new(), choices: BTreeMap::new(), aliases: BTreeMap::new() };
        for item in &module.items {
            let (ns, name) = match item {
                Item::Record(r) => (&r.namespace, &r.name),
                Item::Choice(c) => (&c.namespace, &c.name),
                Item::Unit(u) => (&u.namespace, &u.name),
                Item::TypeAlias(a) => (&a.namespace, &a.name),
                _ => continue,
            };
            for key in [name.clone(), qualify_idempotent(ns, name)] {
                match item {
                    Item::Record(r) => {
                        types.records.insert(key, r);
                    }
                    Item::Choice(c) => {
                        types.choices.insert(key, c);
                    }
                    Item::Unit(u) => {
                        types.aliases.insert(key, &u.base);
                    }
                    Item::TypeAlias(a) => {
                        types.aliases.insert(key, &a.base);
                    }
                    _ => {}
                }
            }
        }
        types
    }

    // @sace-calls shape_at
    /// The replayable shape of `ty`.
    pub(crate) fn shape(&self, ty: &TypeExpr) -> Result<Shape, String> {
        self.shape_at(ty, 0)
    }

    // @sace-calls fields_at
    // @sace-calls int_range
    fn shape_at(&self, ty: &TypeExpr, depth: usize) -> Result<Shape, String> {
        if depth > MAX_TYPE_DEPTH {
            return Err(format!("type `{ty}` nests too deeply (recursive state types are not replayable)"));
        }
        let unsupported = || Err(format!("type `{ty}` is not supported by ITF replay (use integers, Bool, String, records, choices and fixed arrays)"));
        let name = match ty {
            TypeExpr::Named(name) => name,
            TypeExpr::Array { elem, size } => {
                return Ok(Shape::Array { elem: Box::new(self.shape_at(elem, depth + 1)?), len: *size });
            }
            TypeExpr::Generic { name, args } if name == "Array" => {
                let [elem, TypeExpr::Named(size)] = args.as_slice() else { return unsupported() };
                let len = size.parse::<usize>().map_err(|_| format!("array size `{size}` of `{ty}` is not a literal"))?;
                return Ok(Shape::Array { elem: Box::new(self.shape_at(elem, depth + 1)?), len });
            }
            _ => return unsupported(),
        };
        if let Some((min, max)) = int_range(name) {
            return Ok(Shape::Int { ty: name.clone(), min, max });
        }
        match name.as_str() {
            "Bool" => return Ok(Shape::Bool),
            "String" => return Ok(Shape::Str),
            _ => {}
        }
        if let Some(base) = self.aliases.get(name) {
            return self.shape_at(base, depth + 1);
        }
        if let Some(r) = self.records.get(name) {
            if !r.type_params.is_empty() {
                return unsupported();
            }
            let fields = self.fields_at(&r.fields, depth)?;
            return Ok(Shape::Record { name: qualify_idempotent(&r.namespace, &r.name), fields });
        }
        if let Some(c) = self.choices.get(name) {
            if !c.type_params.is_empty() {
                return unsupported();
            }
            let scope = qualify(&c.namespace, "");
            let variant = |v: &ChoiceVariant| -> Result<(String, Vec<(String, Shape)>), String> {
                let tag = v.name.strip_prefix(scope.as_str()).unwrap_or(&v.name);
                Ok((tag.to_string(), self.fields_at(&v.fields, depth)?))
            };
            let variants = c.variants.iter().map(variant).collect::<Result<_, _>>()?;
            return Ok(Shape::Choice { scope, variants });
        }
        unsupported()
    }

    // @sace-calls qualify_idempotent
    /// The qualified name of the record `ty` names (through aliases), resolved from namespace
    /// `ns` first, then globally; `None` for any other type.
    pub(crate) fn record_name(&self, ns: &[String], ty: &TypeExpr) -> Option<String> {
        let mut ty = ty;
        for _ in 0..=MAX_TYPE_DEPTH {
            let TypeExpr::Named(name) = ty else { return None };
            let scoped = qualify_idempotent(ns, name);
            let key = if self.records.contains_key(&scoped) || self.aliases.contains_key(&scoped) { scoped } else { name.clone() };
            if let Some(r) = self.records.get(&key) {
                return Some(qualify_idempotent(&r.namespace, &r.name));
            }
            ty = *self.aliases.get(&key)?;
        }
        None
    }

    // @sace-calls shape_at
    fn fields_at(&self, fields: &[Field], depth: usize) -> Result<Vec<(String, Shape)>, String> {
        fields.iter().map(|f| Ok((f.name.clone(), self.shape_at(&f.ty, depth + 1)?))).collect()
    }
}

/// The values of record `fields` in declaration order; `value` must be an ITF record with
/// exactly those field names.
pub(crate) fn record_values<'v>(fields: &[(String, Shape)], value: &'v ItfValue) -> Result<Vec<&'v ItfValue>, String> {
    let ItfValue::Record(map) = value else {
        return Err(format!("expected a record, the trace has {value}"));
    };
    if let Some(extra) = map.keys().find(|k| !fields.iter().any(|(f, _)| f == *k)) {
        return Err(format!("the trace record has unknown field `{extra}`"));
    }
    fields.iter().map(|(f, _)| map.get(f).ok_or_else(|| format!("the trace record is missing field `{f}`"))).collect()
}

// @sace-calls record_values
// @sace-calls is_unit
/// The payload values of a variant with `fields`: none for a nullary variant (whose payload
/// must be the unit `{"#tup": []}` / `{}`), the payload itself (or its single same-named
/// record field) for one field, else a record of them all.
pub(crate) fn payload_values<'v>(fields: &[(String, Shape)], payload: &'v ItfValue) -> Result<Vec<&'v ItfValue>, String> {
    match fields {
        [] if payload.is_unit() => Ok(Vec::new()),
        [] => Err(format!("a variant without fields takes the unit payload, the trace has {payload}")),
        [(name, _)] => match payload {
            ItfValue::Record(map) if map.len() == 1 && map.contains_key(name) => Ok(map.get(name).into_iter().collect()),
            other => Ok(vec![other]),
        },
        _ => record_values(fields, payload),
    }
}

// @sace-calls variant
/// `(variant index, payload)` of an ITF sum value for a choice with `variants`.
pub(crate) fn choose<'v>(variants: &[(String, Vec<(String, Shape)>)], value: &'v ItfValue) -> Result<(usize, &'v ItfValue), String> {
    let (tag, payload) = value.variant().ok_or_else(|| format!("expected a variant `{{tag, value}}`, the trace has {value}"))?;
    let index = variants.iter().position(|(v, _)| v == tag).ok_or_else(|| format!("unknown variant `{tag}`"))?;
    Ok((index, payload))
}

/// A SAL string literal, or an error for characters it cannot spell (controls other than
/// `\n` / `\t` / `\r`, and the line / paragraph separators U+2028 / U+2029).
pub(crate) fn string_literal(s: &str) -> Result<String, String> {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c.is_control() || c == '\u{2028}' || c == '\u{2029}' => return Err(format!("string {s:?} holds U+{:04X}, which a SAL string literal cannot spell", u32::from(c))),
            c => out.push(c),
        }
    }
    out.push('"');
    Ok(out)
}

// @sace-calls string_literal
// @sace-calls record_values
// @sace-calls payload_values
// @sace-calls choose
// @sace-calls elements
/// `value` written as a SAL literal of `shape`.
pub(crate) fn literal(shape: &Shape, value: &ItfValue) -> Result<String, String> {
    let ctor = |name: &str, fields: &[(String, Shape)], values: &[&ItfValue]| -> Result<String, String> {
        let mut out = name.to_string();
        for (i, ((field, shape), v)) in fields.iter().zip(values).enumerate() {
            let _ = write!(out, "{}{field}: {}", if i == 0 { "(" } else { ", " }, literal(shape, v)?);
        }
        if !fields.is_empty() {
            out.push(')');
        }
        Ok(out)
    };
    match (shape, value) {
        (Shape::Int { ty, min, max }, ItfValue::Int(n)) => {
            if n < min || n > max {
                return Err(format!("{n} does not fit `{ty}`"));
            }
            Ok(n.to_string())
        }
        (Shape::Bool, ItfValue::Bool(b)) => Ok(b.to_string()),
        (Shape::Str, ItfValue::Str(s)) => string_literal(s),
        (Shape::Record { name, fields }, _) => ctor(name, fields, &record_values(fields, value)?),
        (Shape::Choice { scope, variants }, _) => {
            let (index, payload) = choose(variants, value)?;
            let (tag, fields) = variants.get(index).ok_or_else(|| format!("variant index {index} out of range"))?;
            ctor(&format!("{scope}{tag}"), fields, &payload_values(fields, payload)?)
        }
        (Shape::Array { elem, len }, _) => {
            let items = value.elements().ok_or_else(|| format!("expected a list, the trace has {value}"))?;
            if items.len() != *len {
                return Err(format!("expected {len} element(s), the trace has {}", items.len()));
            }
            let items = items.iter().map(|v| literal(elem, v)).collect::<Result<Vec<_>, _>>()?;
            Ok(format!("[{}]", items.join(", ")))
        }
        (Shape::Int { ty, .. }, _) => Err(format!("expected an integer for `{ty}`, the trace has {value}")),
        (Shape::Bool, _) => Err(format!("expected a Bool, the trace has {value}")),
        (Shape::Str, _) => Err(format!("expected a String, the trace has {value}")),
    }
}
