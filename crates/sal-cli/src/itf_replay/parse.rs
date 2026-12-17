//! Reader for the Apalache / Quint Informal Trace Format (ITF, `.itf.json`).
//!
//! Values: JSON booleans, strings and integers, `{"#bigint": "-12"}`, lists (`[..]`),
//! `{"#tup": [..]}`, `{"#set": [..]}`, `{"#map": [[k, v], ..]}`, `{"#unserializable": ".."}`
//! and records (any other object; Quint sum variants are the records `{"tag": .., "value": ..}`).
//! A trace is `{"#meta"?, "vars"?, "states": [..]}`; every state is a record of the trace
//! variables plus `#meta` and Quint's `--mbt` keys `mbt::actionTaken` and `mbt::nondetPicks`.
//! Anything else (`null`, fractions, unknown `#` encodings, missing or extra variables) is
//! rejected so a malformed trace never replays as a vacuous pass.

use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::fmt;

/// Deepest accepted value nesting.
const MAX_DEPTH: usize = 64;

/// Most states replayed from one trace.
pub(crate) const MAX_STATES: usize = 100_000;

/// One ITF value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ItfValue {
    Int(i128),
    Bool(bool),
    Str(String),
    List(Vec<ItfValue>),
    Tup(Vec<ItfValue>),
    Set(Vec<ItfValue>),
    Map(Vec<(ItfValue, ItfValue)>),
    Record(BTreeMap<String, ItfValue>),
    Unserializable(String),
}

impl ItfValue {
    /// `(tag, payload)` of a Quint sum variant `{"tag": "T", "value": v}`.
    pub(crate) fn variant(&self) -> Option<(&str, &Self)> {
        let Self::Record(fields) = self else { return None };
        let Some(Self::Str(tag)) = fields.get("tag") else { return None };
        let payload = fields.get("value")?;
        (fields.len() == 2).then_some((tag.as_str(), payload))
    }

    /// Elements of a list, tuple or set.
    pub(crate) fn elements(&self) -> Option<&[Self]> {
        match self {
            Self::List(xs) | Self::Tup(xs) | Self::Set(xs) => Some(xs),
            _ => None,
        }
    }

    /// `true` for the unit payload of a nullary variant (`{"#tup": []}` or `{}`).
    pub(crate) fn is_unit(&self) -> bool {
        match self {
            Self::Tup(xs) => xs.is_empty(),
            Self::Record(fields) => fields.is_empty(),
            _ => false,
        }
    }
}

/// Writes `items` separated by `, `.
fn join(f: &mut fmt::Formatter<'_>, items: &[ItfValue]) -> fmt::Result {
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            write!(f, ", ")?;
        }
        write!(f, "{item}")?;
    }
    Ok(())
}

// @sace-calls join
// @sace-calls variant
// @sace-calls is_unit
impl fmt::Display for ItfValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int(n) => write!(f, "{n}"),
            Self::Bool(b) => write!(f, "{b}"),
            Self::Str(s) => write!(f, "{s:?}"),
            Self::List(xs) => {
                write!(f, "[")?;
                join(f, xs)?;
                write!(f, "]")
            }
            Self::Tup(xs) => {
                write!(f, "(")?;
                join(f, xs)?;
                write!(f, ")")
            }
            Self::Set(xs) => {
                write!(f, "Set(")?;
                join(f, xs)?;
                write!(f, ")")
            }
            Self::Map(pairs) => {
                write!(f, "Map(")?;
                for (i, (k, v)) in pairs.iter().enumerate() {
                    write!(f, "{}{k} -> {v}", if i > 0 { ", " } else { "" })?;
                }
                write!(f, ")")
            }
            Self::Record(fields) => match self.variant() {
                Some((tag, payload)) if payload.is_unit() => write!(f, "{tag}"),
                Some((tag, payload)) => write!(f, "{tag}({payload})"),
                None => {
                    write!(f, "{{ ")?;
                    for (i, (k, v)) in fields.iter().enumerate() {
                        write!(f, "{}{k}: {v}", if i > 0 { ", " } else { "" })?;
                    }
                    write!(f, " }}")
                }
            },
            Self::Unserializable(s) => write!(f, "<unserializable {s}>"),
        }
    }
}

/// Parses every element of a JSON array.
fn parse_array(items: &[Value], depth: usize) -> Result<Vec<ItfValue>, String> {
    items.iter().map(|v| parse_value(v, depth + 1)).collect()
}

// @sace-calls parse_array
// @sace-calls parse_value
/// Decodes one `#`-tagged ITF encoding (`#bigint`, `#tup`, `#set`, `#map`, `#unserializable`).
fn parse_tagged(key: &str, body: &Value, depth: usize) -> Result<ItfValue, String> {
    let array = || body.as_array().ok_or_else(|| format!("`{key}` expects a JSON array, got {body}"));
    match key {
        "#bigint" => {
            let text = body.as_str().ok_or_else(|| format!("`#bigint` expects a decimal string, got {body}"))?;
            text.parse::<i128>().map(ItfValue::Int).map_err(|_| format!("invalid `#bigint` `{text}`"))
        }
        "#tup" => Ok(ItfValue::Tup(parse_array(array()?, depth)?)),
        "#set" => Ok(ItfValue::Set(parse_array(array()?, depth)?)),
        "#map" => {
            let pair = |p: &Value| match p.as_array().map(Vec::as_slice) {
                Some([k, v]) => Ok((parse_value(k, depth + 1)?, parse_value(v, depth + 1)?)),
                _ => Err(format!("`#map` entries must be `[key, value]` pairs, got {p}")),
            };
            Ok(ItfValue::Map(array()?.iter().map(pair).collect::<Result<_, _>>()?))
        }
        "#unserializable" => Ok(ItfValue::Unserializable(body.to_string())),
        other => Err(format!("unknown ITF encoding `{other}`")),
    }
}

// @sace-calls parse_tagged
// @sace-calls parse_array
/// Decodes one ITF value.
pub(crate) fn parse_value(v: &Value, depth: usize) -> Result<ItfValue, String> {
    if depth > MAX_DEPTH {
        return Err(format!("value nests deeper than {MAX_DEPTH} levels"));
    }
    match v {
        Value::Null => Err("`null` is not an ITF value".to_string()),
        Value::Bool(b) => Ok(ItfValue::Bool(*b)),
        Value::String(s) => Ok(ItfValue::Str(s.clone())),
        Value::Number(n) => {
            let int = n.as_i64().map(i128::from).or_else(|| n.as_u64().map(i128::from));
            int.map(ItfValue::Int).ok_or_else(|| format!("non-integer number `{n}` (ITF writes big integers as {{\"#bigint\": \"..\"}})"))
        }
        Value::Array(items) => Ok(ItfValue::List(parse_array(items, depth)?)),
        Value::Object(obj) => match obj.iter().next() {
            Some((key, body)) if obj.len() == 1 && key.starts_with('#') => parse_tagged(key, body, depth),
            _ => {
                if let Some(key) = obj.keys().find(|k| k.starts_with('#')) {
                    return Err(format!("unexpected `{key}` key in a record"));
                }
                let field = |(k, v): (&String, &Value)| Ok((k.clone(), parse_value(v, depth + 1)?));
                Ok(ItfValue::Record(obj.iter().map(field).collect::<Result<_, String>>()?))
            }
        },
    }
}

/// One trace state: its variables, the Quint action that produced it and its non-`None`
/// nondeterministic picks.
#[derive(Debug, Clone, Default)]
pub(crate) struct ItfState {
    pub vars: BTreeMap<String, ItfValue>,
    pub action: Option<String>,
    pub picks: BTreeMap<String, ItfValue>,
}

/// A parsed ITF trace.
#[derive(Debug, Clone)]
pub(crate) struct ItfTrace {
    /// State variables in `vars` order (the `mbt::` bookkeeping variables excluded).
    pub vars: Vec<String>,
    pub states: Vec<ItfState>,
}

/// `true` for Quint's model-based-testing bookkeeping keys.
fn is_mbt(key: &str) -> bool {
    key.starts_with("mbt::")
}

// @sace-calls parse_value
// @sace-calls variant
/// Decodes `mbt::nondetPicks`: `Some(v)` picks keep `v`, `None` picks are dropped.
fn parse_picks(v: &Value) -> Result<BTreeMap<String, ItfValue>, String> {
    let ItfValue::Record(picks) = parse_value(v, 1)? else {
        return Err("`mbt::nondetPicks` must be a record".to_string());
    };
    let mut out = BTreeMap::new();
    for (name, pick) in picks {
        match pick.variant() {
            Some(("None", _)) => {}
            Some(("Some", value)) => {
                out.insert(name, value.clone());
            }
            _ => {
                out.insert(name, pick);
            }
        }
    }
    Ok(out)
}

// @sace-calls is_mbt
// @sace-calls parse_picks
// @sace-calls parse_value
/// Decodes state `index`, checking it holds exactly the trace variables `vars`.
fn parse_state(index: usize, obj: &Map<String, Value>, vars: &[String]) -> Result<ItfState, String> {
    let mut state = ItfState::default();
    for (key, v) in obj {
        match key.as_str() {
            "#meta" => {}
            "mbt::actionTaken" => {
                let name = v.as_str().ok_or_else(|| format!("state {index}: `mbt::actionTaken` must be a string"))?;
                state.action = Some(name.to_string());
            }
            "mbt::nondetPicks" => state.picks = parse_picks(v).map_err(|e| format!("state {index}: {e}"))?,
            key if is_mbt(key) => {}
            key if key.starts_with('#') => return Err(format!("state {index}: unexpected key `{key}`")),
            key if !vars.iter().any(|var| var == key) => {
                return Err(format!("state {index} has variable `{key}`, which `vars` does not list"));
            }
            key => {
                let value = parse_value(v, 1).map_err(|e| format!("state {index}, variable `{key}`: {e}"))?;
                state.vars.insert(key.to_string(), value);
            }
        }
    }
    if let Some(missing) = vars.iter().find(|var| !state.vars.contains_key(*var)) {
        return Err(format!("state {index} is missing variable `{missing}`"));
    }
    Ok(state)
}

// @sace-calls parse_state
// @sace-calls is_mbt
/// Parses an ITF document.
pub(crate) fn parse_trace(text: &str) -> Result<ItfTrace, String> {
    let doc: Value = serde_json::from_str(text).map_err(|e| format!("not valid JSON: {e}"))?;
    let top = doc.as_object().ok_or("the top level must be a JSON object")?;
    let states = top.get("states").and_then(Value::as_array).ok_or("missing `states` array")?;
    if states.is_empty() || states.len() > MAX_STATES {
        return Err(format!("`states` must hold 1 to {MAX_STATES} states, got {}", states.len()));
    }
    let vars: Vec<String> = if let Some(list) = top.get("vars") {
        let list = list.as_array().ok_or("`vars` must be an array of strings")?;
        let names: Option<Vec<&str>> = list.iter().map(Value::as_str).collect();
        names.ok_or("`vars` must be an array of strings")?.into_iter().map(str::to_string).collect()
    } else {
        let first = states.first().and_then(Value::as_object).ok_or("state 0 must be a JSON object")?;
        first.keys().cloned().collect()
    };
    let vars: Vec<String> = vars.into_iter().filter(|v| !is_mbt(v) && !v.starts_with('#')).collect();
    if vars.is_empty() {
        return Err("the trace has no state variables".to_string());
    }
    let mut parsed = Vec::with_capacity(states.len());
    for (index, state) in states.iter().enumerate() {
        let obj = state.as_object().ok_or_else(|| format!("state {index} must be a JSON object"))?;
        parsed.push(parse_state(index, obj, &vars)?);
    }
    Ok(ItfTrace { vars, states: parsed })
}
