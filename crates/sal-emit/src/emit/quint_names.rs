//! Quint identifiers for `sal emit quint`: keyword / built-in escaping, the module-level name
//! table (types, sum-type constructors, functions, contract clauses) and per-function local
//! names derived from `FIR` binder hints. Every name the emitter's own runtime takes starts
//! with `sal` / `Sal` and an uppercase letter or digit, so a user name of that shape is renamed.

use super::{EmitError, quint_unsupported};
use sal_mir::fir::{FirBind, FirModule, FirType, FirVar};
use std::collections::{BTreeMap, BTreeSet};

/// Quint keywords, built-in types and built-in operators (Quint rejects redefining any).
const QUINT_RESERVED: &[&str] = &[
    "Bool", "Int", "List", "Map", "Nat", "Rec", "Set", "Tup", "action", "actionAll", "actionAny", "all",
    "allLists", "allListsUpTo", "always", "and", "any", "append", "as", "assert", "assign", "assume", "bool",
    "chooseConst", "chooseSome", "concat", "const", "contains", "def", "else", "enabled", "eq", "eventually",
    "exclude", "exists", "existsConst", "expect", "export", "fail", "false", "field", "fieldNames", "filter",
    "flatten", "fold", "foldl", "foldr", "forall", "forallConst", "from", "get", "getOnlyElement", "guarantees",
    "head", "iadd", "idiv", "if", "ifElse", "iff", "igt", "igte", "ilt", "ilte", "imod", "implies", "import",
    "imul", "in", "indices", "int", "intersect", "ipow", "isFinite", "isub", "item", "iuminus", "keys", "label",
    "length", "list", "map", "mapBy", "match", "matchVariant", "module", "mustChange", "neq", "next", "nondet",
    "not", "notin", "nth", "oneOf", "or", "orKeep", "powerset", "pure", "put", "q", "range", "replaceAt", "reps",
    "run", "select", "set", "setBy", "setOfMaps", "setToMap", "size", "slice", "str", "strongFair", "subseteq",
    "tail", "temporal", "then", "to", "true", "tuple", "tuples", "type", "union", "val", "var", "variant",
    "weakFair", "with",
];

/// `true` for a name the emitter's runtime owns (`sal` / `Sal` then an uppercase letter or digit).
pub(super) fn quint_runtime_name(name: &str) -> bool {
    let rest = name.strip_prefix("sal").or_else(|| name.strip_prefix("Sal"));
    rest.is_some_and(|r| r.is_empty() || r.starts_with(|c: char| c.is_ascii_uppercase() || c.is_ascii_digit()))
}

/// `raw` as an identifier: other characters become `_`, leading underscores are dropped, a
/// runtime-shaped name gets a `u_` prefix, and an empty or digit-led one starts with `fallback`.
pub(super) fn quint_sanitize(raw: &str, fallback: &str) -> String {
    let mapped: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    let trimmed = mapped.trim_start_matches('_');
    let name = if trimmed.is_empty() || trimmed.starts_with(|c: char| c.is_ascii_digit()) {
        format!("{fallback}{trimmed}")
    } else {
        trimmed.to_string()
    };
    if quint_runtime_name(&name) { format!("u_{name}") } else { name }
}

/// `true` for a Quint keyword, built-in type or built-in operator.
pub(super) fn quint_reserved(name: &str) -> bool {
    QUINT_RESERVED.contains(&name)
}

/// A record field label before disambiguation (keywords and built-ins get a trailing `_`).
// @sace-calls quint_reserved
fn quint_field_base(raw: &str) -> String {
    let name = quint_sanitize(raw, "f");
    if quint_reserved(&name) { format!("{name}_") } else { name }
}

/// A type name: separators become `_`, leading `_` / `sal_` namespace prefixes are dropped and
/// the result starts with an ASCII uppercase letter (Quint type names must).
// @sace-calls quint_upper_first
fn quint_type_base(raw: &str) -> String {
    let mapped: String = raw.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
    let mut name = mapped.trim_start_matches('_');
    while let Some(rest) = name.strip_prefix("sal_") {
        name = rest.trim_start_matches('_');
    }
    if name.starts_with(|c: char| c.is_ascii_alphabetic()) { quint_upper_first(name) } else { format!("T{name}") }
}

fn quint_upper_first(s: &str) -> String {
    let mut chars = s.chars();
    chars.next().map_or_else(String::new, |c| c.to_ascii_uppercase().to_string() + chars.as_str())
}

/// Module-level Quint names of one `FIR` module (one namespace: Quint keeps types, constructors
/// and definitions apart, but a single table keeps every emitted name unambiguous).
#[derive(Debug, Default)]
pub(super) struct QuintNames {
    taken: BTreeSet<String>,
    types: BTreeMap<String, String>,
    ctors: BTreeMap<(String, String), String>,
    by_variant: BTreeMap<String, Vec<String>>,
    defs: BTreeMap<String, String>,
    /// Record / variant field labels: injective over every field name of the module.
    fields: BTreeMap<String, String>,
}

impl QuintNames {
    /// `base` (a runtime-shaped one prefixed `U_` / `u_`), or `base_`, `base__`, ... : the first
    /// name no keyword, built-in, runtime name or earlier name takes.
    // @sace-calls quint_runtime_name
    fn quint_claim(&mut self, base: String) -> String {
        let upper = base.starts_with(|c: char| c.is_ascii_uppercase());
        let mut name = if quint_runtime_name(&base) { format!("{}_{base}", if upper { "U" } else { "u" }) } else { base };
        while QUINT_RESERVED.contains(&name.as_str()) || self.taken.contains(&name) {
            name.push('_');
        }
        self.taken.insert(name.clone());
        name
    }

    /// Names every record, choice, variant, function, law and contract clause of `fir`.
    // @sace-calls quint_claim
    // @sace-calls quint_type_base
    // @sace-calls quint_new_fields
    pub(super) fn quint_new(fir: &FirModule) -> Self {
        let mut names = Self::default();
        names.quint_new_fields(fir);
        for raw in fir.records.keys().chain(fir.choices.keys()) {
            let name = names.quint_claim(quint_type_base(raw));
            names.types.insert(raw.clone(), name);
        }
        let short = |choice: &str, variant: &str| {
            let tail = variant.strip_prefix(choice).and_then(|t| t.strip_prefix("__")).unwrap_or(variant);
            quint_upper_first(&quint_sanitize(tail, "V"))
        };
        let mut counts: BTreeMap<String, usize> = BTreeMap::new();
        for c in fir.choices.values() {
            for v in &c.variants {
                *counts.entry(short(&c.name, &v.name)).or_default() += 1;
            }
        }
        for c in fir.choices.values() {
            let ty = names.types.get(&c.name).cloned().unwrap_or_default();
            for v in &c.variants {
                let s = short(&c.name, &v.name);
                let base = if counts.get(&s).copied().unwrap_or(0) > 1 || names.taken.contains(&s) { format!("{ty}_{s}") } else { s };
                let ctor = names.quint_claim(base);
                names.ctors.insert((c.name.clone(), v.name.clone()), ctor);
                names.by_variant.entry(v.name.clone()).or_default().push(c.name.clone());
            }
        }
        let idx = |cs: &[sal_mir::fir::FirClause]| cs.iter().map(|c| c.index).collect::<Vec<u32>>();
        let owners = fir.functions.iter().map(|f| (&f.name, idx(&f.requires), idx(&f.ensures)));
        let laws = fir.laws.iter().map(|l| (&l.name, idx(&l.requires), idx(&l.ensures)));
        let owners: Vec<_> = owners.chain(laws).filter(|(raw, ..)| !raw.starts_with("__sal_eq_")).collect();
        for (raw, ..) in &owners {
            let name = names.quint_claim(quint_sanitize(raw, "f"));
            names.defs.insert((*raw).clone(), name);
        }
        for (raw, req, ens) in owners {
            let base = names.defs.get(raw).cloned().unwrap_or_default();
            for (kind, indices) in [("requires", req), ("ensures", ens)] {
                for i in indices {
                    let name = names.quint_claim(format!("{base}_{kind}_{i}"));
                    names.defs.insert(format!("{raw}#{kind}#{i}"), name);
                }
            }
        }
        names
    }

    /// Names every field label: labels that need no escaping keep their spelling, then each
    /// escaped one (`type` -> `type_`, `_x` -> `x`) takes the first spelling no other label has.
    // @sace-calls quint_field_base
    fn quint_new_fields(&mut self, fir: &FirModule) {
        let records = fir.records.values().flat_map(|r| &r.fields);
        let variants = fir.choices.values().flat_map(|c| c.variants.iter().flat_map(|v| &v.fields));
        let raws: BTreeSet<&String> = records.chain(variants).map(|(f, _)| f).collect();
        let (plain, escaped): (Vec<&String>, Vec<&String>) = raws.into_iter().partition(|r| quint_field_base(r) == **r);
        let mut used = BTreeSet::new();
        for raw in plain.into_iter().chain(escaped) {
            let mut name = quint_field_base(raw);
            while used.contains(&name) {
                name.push('_');
            }
            used.insert(name.clone());
            self.fields.insert(raw.clone(), name);
        }
    }

    /// The Quint label of record / variant field `raw` (the same in type declarations,
    /// constructors, field accesses, `with` updates and `match` bindings).
    // @sace-calls quint_field_base
    pub(super) fn quint_field(&self, raw: &str) -> String {
        self.fields.get(raw).cloned().unwrap_or_else(|| quint_field_base(raw))
    }

    /// The Quint type alias of record or choice `raw`.
    pub(super) fn quint_ty(&self, raw: &str) -> Result<&str, EmitError> {
        self.types.get(raw).map(String::as_str).ok_or_else(|| quint_unsupported(format!("unknown type `{raw}`")))
    }

    /// The constructor of `variant`, in `choice` when known (else the only choice declaring it).
    pub(super) fn quint_ctor(&self, choice: Option<&str>, variant: &str) -> Result<&str, EmitError> {
        let owners = self.by_variant.get(variant).map_or(&[][..], Vec::as_slice);
        let choice = match (choice, owners) {
            (Some(c), _) => c,
            (None, [only]) => only.as_str(),
            _ => return Err(quint_unsupported(format!("ambiguous or unknown variant `{variant}`"))),
        };
        let key = (choice.to_string(), variant.to_string());
        self.ctors.get(&key).map(String::as_str).ok_or_else(|| quint_unsupported(format!("unknown variant `{variant}`")))
    }

    /// The definition of function or law `raw`, or of its contract clause (`kind` `requires` /
    /// `ensures`, index `i`).
    pub(super) fn quint_def(&self, raw: &str, clause: Option<(&str, u32)>) -> Result<&str, EmitError> {
        let key = clause.map_or_else(|| raw.to_string(), |(kind, i)| format!("{raw}#{kind}#{i}"));
        self.defs.get(&key).map(String::as_str).ok_or_else(|| quint_unsupported(format!("call to unknown function `{raw}`")))
    }

    fn quint_taken(&self, name: &str) -> bool {
        QUINT_RESERVED.contains(&name) || quint_runtime_name(name) || self.taken.contains(name)
    }
}

/// Per-function local names and types of `FIR` variables.
#[derive(Debug, Default)]
pub(super) struct QuintLocals {
    names: BTreeMap<FirVar, String>,
    types: BTreeMap<FirVar, FirType>,
    used: BTreeSet<String>,
    next_temp: u32,
}

impl QuintLocals {
    /// Binds `b` under its sanitized, lower-camel MIR hint (`v` if none), made unique in the
    /// function and kept clear of every module-level name.
    // @sace-calls quint_taken
    pub(super) fn quint_bind(&mut self, names: &QuintNames, b: &FirBind) -> String {
        let base = quint_sanitize(&b.hint, "v");
        let mut chars = base.chars();
        let base = chars.next().map_or_else(|| "v".to_string(), |c| c.to_ascii_lowercase().to_string() + chars.as_str());
        let mut name = base.clone();
        let mut n = 1;
        while names.quint_taken(&name) || self.used.contains(&name) {
            n += 1;
            name = format!("{base}_{n}");
        }
        self.used.insert(name.clone());
        self.names.insert(b.var, name.clone());
        self.types.insert(b.var, b.ty.clone());
        name
    }

    /// Binds a synthetic variable `v` (an emitter temporary) to the name `name`.
    pub(super) fn quint_bind_temp(&mut self, v: FirVar, name: &str, ty: Option<FirType>) {
        self.names.insert(v, name.to_string());
        if let Some(ty) = ty {
            self.types.insert(v, ty);
        }
    }

    pub(super) fn quint_name(&self, v: FirVar) -> Result<&str, EmitError> {
        self.names.get(&v).map(String::as_str).ok_or_else(|| quint_unsupported(format!("unbound FIR variable v{}", v.0)))
    }

    pub(super) fn quint_var_type(&self, v: FirVar) -> Option<&FirType> {
        self.types.get(&v)
    }

    /// A fresh emitter temporary `sal<stem><n>` (runtime-shaped, so no user name can take it).
    pub(super) fn quint_temp(&mut self, stem: &str) -> String {
        self.next_temp += 1;
        format!("sal{stem}{}", self.next_temp)
    }
}
