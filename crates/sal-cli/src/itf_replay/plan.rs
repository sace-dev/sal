//! Replay plan: SAL source for the generated harness that replays a trace through the user's
//! own functions, and the checks to run against it.
//!
//! State `k` is rebuilt by `itfReplayA<k>()`, which applies the trace action of state `k` (a
//! SAL function of the same name; `init` / `step` without `mbt::actionTaken`) to
//! `itfReplayA<k-1>()` with the state's `mbt::nondetPicks` as its remaining arguments, matched
//! by parameter name. The trace variables must be exactly the fields of the state record. Each
//! state gets an `Int64` probe function (`itfReplayP<n>`) that only runs the transition (so a
//! trap is caught even without other probes), one per scalar leaf of every trace variable that
//! reads it back from the JIT-compiled state, and one per invariant
//! `inv<Name>(s: State) returns Bool` or `invariant<Name>(s: State) returns Bool`.
//! Generated code lives in the root namespace, so it spells
//! records, variants and functions of a `namespace` qualified (`Bank::Open`).

use super::parse::{ItfState, ItfTrace, ItfValue};
use super::shape::{Shape, Types, choose, payload_values, record_values, string_literal};
use sal_core::{Module, qualify_idempotent};
use sal_core::ast::{EffectSet, FnDecl, Item, Param, ParamMode, TypeExpr};
use std::fmt::Write as _;

/// Prefix of every generated SAL item.
pub(crate) const PREFIX: &str = "itfReplay";

/// Most probe functions one replay may generate.
const MAX_PROBES: usize = 50_000;

/// How a probe's `Int64` result is read back.
#[derive(Debug, Clone)]
pub(crate) enum Observe {
    Int,
    Bool,
    /// The index of the active variant, with every variant name.
    Tag(Vec<String>),
    /// `1` when the leaf equals the expected literal (strings and integers wider than `Int64`).
    Eq,
}

/// The check of one expected leaf.
#[derive(Debug, Clone)]
pub(crate) enum Check {
    Probe { probe: String, observe: Observe, want: i128 },
    /// The trace value cannot be held by the SAL type, a divergence by construction.
    Static(String),
}

/// One expected scalar of a trace state.
#[derive(Debug, Clone)]
pub(crate) struct Leaf {
    pub path: String,
    pub shown: String,
    pub check: Check,
    /// Index of the variant-tag leaf this payload leaf sits under (skipped if that mismatched).
    pub guard: Option<usize>,
}

/// The replay of one trace state.
#[derive(Debug, Clone)]
pub(crate) struct StepPlan {
    pub call: String,
    pub action: String,
    /// Probe that only runs the transition (returns `0`), so its traps are never missed.
    pub exec: String,
    pub leaves: Vec<Leaf>,
    /// `(invariant, probe)` pairs.
    pub invariants: Vec<(String, String)>,
    /// Why this state's action cannot be replayed at all.
    pub blocked: Option<String>,
}

/// A complete replay plan.
#[derive(Debug, Clone)]
pub(crate) struct Plan {
    pub state: String,
    pub invariants: Vec<String>,
    pub source: String,
    pub probes: Vec<String>,
    pub steps: Vec<StepPlan>,
}

/// One projection from a value to a part of it.
enum Seg {
    Field(String),
    Index(usize),
    /// Field `pos` of `variant` (of `arity` fields); `multi` when the choice has other variants.
    Payload { variant: String, arity: usize, pos: usize, multi: bool },
}

/// What a probe returns about its leaf.
enum Final {
    Int,
    Bool,
    Eq(String),
    Tag(Vec<(String, usize)>),
}

/// The final statement of a probe reading `expr`.
fn final_stmt(expr: &str, fin: &Final) -> String {
    match fin {
        Final::Int => format!("return {expr} as Int64\n"),
        Final::Bool => format!("if {expr}\nreturn 1\nend\nreturn 0\n"),
        Final::Eq(lit) => format!("if {expr} == {lit}\nreturn 1\nend\nreturn 0\n"),
        Final::Tag(variants) => {
            let mut out = format!("match {expr}\n");
            for (i, (name, arity)) in variants.iter().enumerate() {
                let pats = if *arity == 0 { String::new() } else { format!("({})", vec!["_"; *arity].join(", ")) };
                let _ = write!(out, "case {name}{pats}\nreturn {i}\n");
            }
            out + "end\n"
        }
    }
}

// @sace-calls final_stmt
/// A probe body reading `segs` out of `expr`, binding variant payloads with nested `match`es.
fn probe_body(expr: &str, segs: &[Seg], fin: &Final, depth: usize) -> String {
    match segs.split_first() {
        None => final_stmt(expr, fin),
        Some((Seg::Field(f), rest)) => probe_body(&format!("{expr}.{f}"), rest, fin, depth),
        Some((Seg::Index(i), rest)) => probe_body(&format!("arrayGet({expr}, {i})"), rest, fin, depth),
        Some((Seg::Payload { variant, arity, pos, multi }, rest)) => {
            let bind = format!("{PREFIX}B{depth}");
            let pats: Vec<&str> = (0..*arity).map(|j| if j == *pos { bind.as_str() } else { "_" }).collect();
            let head = format!("match {expr}\ncase {variant}({})\n", pats.join(", "));
            let inner = probe_body(&bind, rest, fin, depth + 1);
            let other = if *multi { "else\nreturn 0\n" } else { "" };
            format!("{head}{inner}{other}end\n")
        }
    }
}

/// Generated functions and probes.
#[derive(Default)]
struct Gen {
    funcs: Vec<(String, String, String)>,
    probes: Vec<String>,
}

impl Gen {
    /// Adds an `Int64` probe function with `body` (at most [`MAX_PROBES`]); returns its name.
    fn add_probe(&mut self, body: String) -> Result<String, String> {
        if self.probes.len() >= MAX_PROBES {
            return Err(format!("the trace needs more than {MAX_PROBES} probes; replay a shorter trace"));
        }
        let name = format!("{PREFIX}P{}", self.probes.len());
        self.funcs.push((name.clone(), "Int64".to_string(), body));
        self.probes.push(name.clone());
        Ok(name)
    }

    // @sace-calls probe_body
    // @sace-calls add_probe
    /// Adds a probe of `segs` in state `k`; returns its name.
    fn probe(&mut self, k: usize, segs: &[Seg], fin: &Final) -> Result<String, String> {
        self.add_probe(probe_body(&format!("{PREFIX}A{k}()"), segs, fin, 0))
    }

    // @sace-calls probe
    // @sace-calls choose
    // @sace-calls payload_values
    // @sace-calls record_values
    // @sace-calls string_literal
    // @sace-calls is_wide_int
    // @sace-calls elements
    /// Adds the leaves of trace `value` (of SAL `shape`) at `path` in state `k`.
    fn walk(&mut self, k: usize, at: (&Shape, &ItfValue), segs: &mut Vec<Seg>, path: &str, guard: Option<usize>, leaves: &mut Vec<Leaf>) -> Result<(), String> {
        let (shape, value) = at;
        let mut leaf = |check: Check, shown: String| leaves.push(Leaf { path: path.to_string(), shown, check, guard });
        let fixed = |why: String| Check::Static(why);
        match (shape, value) {
            (Shape::Int { ty, min, max }, ItfValue::Int(n)) if shape.is_wide_int() => {
                let check = if n < min || n > max {
                    fixed(format!("{n} does not fit `{ty}`"))
                } else {
                    Check::Probe { probe: self.probe(k, segs, &Final::Eq(n.to_string()))?, observe: Observe::Eq, want: 1 }
                };
                leaf(check, n.to_string());
            }
            (Shape::Int { .. }, ItfValue::Int(n)) => leaf(Check::Probe { probe: self.probe(k, segs, &Final::Int)?, observe: Observe::Int, want: *n }, n.to_string()),
            (Shape::Bool, ItfValue::Bool(b)) => leaf(Check::Probe { probe: self.probe(k, segs, &Final::Bool)?, observe: Observe::Bool, want: i128::from(*b) }, b.to_string()),
            (Shape::Str, ItfValue::Str(s)) => {
                let check = match string_literal(s) {
                    Ok(lit) => Check::Probe { probe: self.probe(k, segs, &Final::Eq(lit))?, observe: Observe::Eq, want: 1 },
                    Err(e) => fixed(e),
                };
                leaf(check, value.to_string());
            }
            (Shape::Int { ty, .. }, _) => leaf(fixed(format!("expected an integer for `{ty}`")), value.to_string()),
            (Shape::Bool, _) => leaf(fixed("expected a Bool".to_string()), value.to_string()),
            (Shape::Str, _) => leaf(fixed("expected a String".to_string()), value.to_string()),
            (Shape::Record { fields, .. }, _) => match record_values(fields, value) {
                Err(e) => leaf(fixed(e), value.to_string()),
                Ok(values) => {
                    for ((name, field), v) in fields.iter().zip(values) {
                        segs.push(Seg::Field(name.clone()));
                        self.walk(k, (field, v), segs, &format!("{path}.{name}"), guard, leaves)?;
                        segs.pop();
                    }
                }
            },
            (Shape::Choice { scope, variants }, _) => match choose(variants, value) {
                Err(e) => leaf(fixed(e), value.to_string()),
                Ok((index, payload)) => {
                    let names: Vec<String> = variants.iter().map(|(n, _)| n.clone()).collect();
                    let arities = variants.iter().map(|(n, f)| (format!("{scope}{n}"), f.len())).collect();
                    let probe = self.probe(k, segs, &Final::Tag(arities))?;
                    let want = i128::try_from(index).map_err(|e| e.to_string())?;
                    let Some((tag, fields)) = variants.get(index) else { return Err(format!("variant index {index} out of range")) };
                    leaf(Check::Probe { probe, observe: Observe::Tag(names), want }, tag.clone());
                    let tag_leaf = leaves.len().checked_sub(1);
                    match payload_values(fields, payload) {
                        Err(e) => leaves.push(Leaf { path: format!("{path}.{tag}"), shown: payload.to_string(), check: fixed(e), guard: tag_leaf }),
                        Ok(values) => {
                            for (pos, ((name, field), v)) in fields.iter().zip(values).enumerate() {
                                segs.push(Seg::Payload { variant: format!("{scope}{tag}"), arity: fields.len(), pos, multi: variants.len() > 1 });
                                self.walk(k, (field, v), segs, &format!("{path}.{tag}.{name}"), tag_leaf, leaves)?;
                                segs.pop();
                            }
                        }
                    }
                }
            },
            (Shape::Array { elem, len }, _) => match value.elements() {
                Some(items) if items.len() == *len => {
                    for (i, v) in items.iter().enumerate() {
                        segs.push(Seg::Index(i));
                        self.walk(k, (elem, v), segs, &format!("{path}[{i}]"), guard, leaves)?;
                        segs.pop();
                    }
                }
                Some(items) => leaf(fixed(format!("expected {len} element(s), the trace has {}", items.len())), value.to_string()),
                None => leaf(fixed("expected a list".to_string()), value.to_string()),
            },
        }
        Ok(())
    }
}

/// The last segment of a (possibly `::`-qualified) name.
fn plain_name(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

// @sace-calls qualify_idempotent
// @sace-calls plain_name
/// The function `name` of `fns`: by qualified name, else by its last segment (ITF action
/// names are unqualified, the checker qualifies functions declared in a `namespace`).
fn find_fn<'m>(fns: &[&'m FnDecl], name: &str) -> Option<&'m FnDecl> {
    let qualified = fns.iter().find(|f| qualify_idempotent(&f.sig.namespace, &f.sig.name) == name);
    qualified.or_else(|| fns.iter().find(|f| plain_name(&f.sig.name) == name)).copied()
}

// @sace-calls plain_name
/// `true` for invariant names: `inv` or `invariant` then an uppercase letter or `_`
/// (`invNoOverdraft`, `invariantAll`).
fn is_invariant_name(name: &str) -> bool {
    let plain = plain_name(name);
    ["invariant", "inv"].iter().any(|prefix| {
        plain.strip_prefix(prefix).and_then(|rest| rest.chars().next()).is_some_and(|c| c.is_ascii_uppercase() || c == '_')
    })
}

/// A resolved trace action: harness body, display text and the effects it needs.
struct Call {
    body: String,
    shown: String,
    effects: EffectSet,
}

// @sace-calls find_fn
// @sace-calls shape
// @sace-calls literal
// @sace-calls record_name
// @sace-calls qualify_idempotent
/// Resolves the action of state `k` (its SAL function and arguments) on the state record
/// `state_ty` (qualified). Quint picks every `nondet` in scope, so picks that are not
/// parameters of the action are ignored.
fn resolve_call(fns: &[&FnDecl], types: &Types<'_>, state_ty: &str, k: usize, state: &ItfState) -> Result<Call, String> {
    let name = state.action.clone().unwrap_or_else(|| if k == 0 { "init" } else { "step" }.to_string());
    let f = find_fn(fns, &name).ok_or_else(|| format!("no SAL function `{name}` implements trace action `{name}`"))?;
    let sig = &f.sig;
    if !sig.type_params.is_empty() {
        return Err(format!("action `{name}` is generic; replay needs a concrete function"));
    }
    let (first, picked) = if k == 0 { (None, sig.params.as_slice()) } else { sig.params.split_first().map(|(p, rest)| (Some(p), rest)).ok_or_else(|| format!("action `{name}` takes no state parameter"))? };
    let unit = TypeExpr::unit();
    let is_state = |ty: &TypeExpr| types.record_name(&sig.namespace, ty).as_deref() == Some(state_ty);
    let by_edit = match first {
        _ if k == 0 && !is_state(&sig.ret) => return Err(format!("initial action `{name}` returns `{}`, not the state `{state_ty}`", sig.ret)),
        None => false,
        Some(p) if !is_state(&p.ty) => return Err(format!("action `{name}` must take the state `{state_ty}` as its first parameter, not `{}`", p.ty)),
        Some(p) if p.mode == ParamMode::Read && is_state(&sig.ret) => false,
        Some(p) if p.mode == ParamMode::Edit && sig.ret == unit => true,
        Some(_) => return Err(format!("action `{name}` must be `(s: {state_ty}, ..) returns {state_ty}` or `(edit s: {state_ty}, ..)`")),
    };
    let (mut args, mut shown) = (Vec::new(), Vec::new());
    for p in picked {
        if p.mode != ParamMode::Read {
            return Err(format!("action `{name}` parameter `{}` must be a plain (read) parameter", p.name));
        }
        let v = state.picks.get(&p.name).ok_or_else(|| format!("action `{name}` parameter `{}` has no `mbt::nondetPicks` value", p.name))?;
        let shape = types.shape(&p.ty).map_err(|e| format!("action `{name}` parameter `{}`: {e}", p.name))?;
        args.push(super::shape::literal(&shape, v).map_err(|e| format!("pick `{}` = {v}: {e}", p.name))?);
        shown.push(format!("{} = {v}", p.name));
    }
    let callee = qualify_idempotent(&sig.namespace, &sig.name);
    let prev = format!("{PREFIX}A{}()", k.saturating_sub(1));
    let body = if by_edit {
        let mut tail = String::new();
        for a in &args {
            let _ = write!(tail, ", {a}");
        }
        format!("var {PREFIX}S = {prev}\n{callee}(edit {PREFIX}S{tail})\nreturn {PREFIX}S\n")
    } else {
        let all: Vec<String> = first.map(|_| prev).into_iter().chain(args).collect();
        format!("return {callee}({})\n", all.join(", "))
    };
    Ok(Call { body, shown: format!("{name}({})", shown.join(", ")), effects: sig.effects.clone() })
}

/// The fields of state record `state` in trace-variable order. The trace variables must be
/// exactly the record's fields: an unknown variable or an unreplayed field fails closed.
fn state_vars<'s>(state: &str, fields: &'s [(String, Shape)], vars: &[String]) -> Result<Vec<&'s (String, Shape)>, String> {
    let names = || fields.iter().map(|(f, _)| f.as_str()).collect::<Vec<_>>().join(", ");
    let mut out = Vec::with_capacity(vars.len());
    for var in vars {
        let field = fields.iter().find(|(f, _)| f == var);
        out.push(field.ok_or_else(|| format!("trace variable `{var}` is not a field of state record `{state}` (fields: {})", names()))?);
    }
    if let Some((missing, _)) = fields.iter().find(|(f, _)| !vars.contains(f)) {
        return Err(format!("field `{missing}` of state record `{state}` is missing from the trace variables (fields: {})", names()));
    }
    Ok(out)
}

// @sace-calls new
// @sace-calls shape
// @sace-calls resolve_call
// @sace-calls walk
// @sace-calls is_invariant_name
// @sace-calls find_fn
// @sace-calls record_name
// @sace-calls state_vars
// @sace-calls add_probe
// @sace-calls qualify_idempotent
/// Plans the replay of `trace` against `module`.
pub(crate) fn build(module: &Module, trace: &ItfTrace) -> Result<Plan, String> {
    let fns: Vec<&FnDecl> = module.items.iter().filter_map(|i| if let Item::Fn(f) = i { Some(f) } else { None }).collect();
    if let Some(f) = fns.iter().find(|f| f.sig.name.starts_with(PREFIX)) {
        return Err(format!("function `{}` uses the reserved replay prefix `{PREFIX}`", f.sig.name));
    }
    let types = Types::new(module);
    let first = trace.states.first().ok_or("the trace has no states")?;
    let init = first.action.clone().unwrap_or_else(|| "init".to_string());
    let init_fn = find_fn(&fns, &init).ok_or_else(|| format!("no SAL function `{init}` builds the trace's initial state (state 0)"))?;
    let ret = &init_fn.sig.ret;
    let not_record = || format!("initial action `{init}` must return a record, not `{ret}`");
    let state = types.record_name(&init_fn.sig.namespace, ret).ok_or_else(not_record)?;
    let Shape::Record { fields, .. } = types.shape(&TypeExpr::named(state.as_str()))? else {
        return Err(not_record());
    };
    let vars = state_vars(&state, &fields, &trace.vars)?;
    let unit_bool = TypeExpr::named("Bool");
    let invariant = |f: &&&FnDecl| {
        let on_state = |p: &Param| p.mode == ParamMode::Read && types.record_name(&f.sig.namespace, &p.ty).as_deref() == Some(state.as_str());
        let one = matches!(f.sig.params.as_slice(), [p] if on_state(p));
        is_invariant_name(&f.sig.name) && one && f.sig.ret == unit_bool && f.sig.type_params.is_empty()
    };
    let invariants: Vec<&FnDecl> = fns.iter().filter(invariant).copied().collect();
    let mut effects = EffectSet::none();
    for f in &invariants {
        effects.effects.extend(f.sig.effects.effects.iter().cloned());
    }
    let (mut g, mut steps) = (Gen::default(), Vec::new());
    for (k, st) in trace.states.iter().enumerate() {
        let action = st.action.clone().unwrap_or_else(|| if k == 0 { "init" } else { "step" }.to_string());
        let call = match resolve_call(&fns, &types, &state, k, st) {
            Ok(call) => call,
            Err(why) => {
                steps.push(StepPlan { call: action.clone(), action, exec: String::new(), leaves: Vec::new(), invariants: Vec::new(), blocked: Some(why) });
                break;
            }
        };
        effects.effects.extend(call.effects.effects.iter().cloned());
        g.funcs.push((format!("{PREFIX}A{k}"), state.clone(), call.body));
        let exec = g.add_probe(format!("let {PREFIX}X = {PREFIX}A{k}()\nreturn 0\n"))?;
        let mut leaves = Vec::new();
        for (var, shape) in &vars {
            let value = st.vars.get(var).ok_or_else(|| format!("state {k} is missing variable `{var}`"))?;
            g.walk(k, (shape, value), &mut vec![Seg::Field(var.clone())], var, None, &mut leaves)?;
        }
        let mut checks = Vec::new();
        for inv in &invariants {
            let callee = qualify_idempotent(&inv.sig.namespace, &inv.sig.name);
            let name = g.add_probe(format!("if {callee}({PREFIX}A{k}())\nreturn 1\nend\nreturn 0\n"))?;
            checks.push((callee, name));
        }
        steps.push(StepPlan { call: call.shown, action, exec, leaves, invariants: checks, blocked: None });
    }
    let effects = if effects.is_pure() { String::new() } else { format!(" effects {effects}") };
    let mut source = String::new();
    for (name, ret, body) in &g.funcs {
        let _ = write!(source, "function {name}() returns {ret}{effects} do\n{body}end\n\n");
    }
    let invariants = invariants.iter().map(|f| qualify_idempotent(&f.sig.namespace, &f.sig.name)).collect();
    Ok(Plan { state, invariants, source, probes: g.probes, steps })
}

#[cfg(test)]
mod tests {
    use super::is_invariant_name;

    // @sace-calls is_invariant_name
    #[test]
    fn invariant_name_matches_inv_and_invariant_prefixes_only() {
        for good in ["invAll", "inv_bounds", "invariantAll", "invariantBounds", "invariant_bounds", "Bank::invAll", "Bank::invariantAll"] {
            assert!(is_invariant_name(good), "expected `{good}` to be an invariant name");
        }
        for bad in ["inv", "invariant", "invert", "invalid", "invariants", "inv1", "invariant1", "Bank::invert", "Bank::invariants"] {
            assert!(!is_invariant_name(bad), "expected `{bad}` not to be an invariant name");
        }
    }
}
