//! `FIR` 3.3: copy-on-write `Own<T>` boxes and recursive algebraic data types.
//!
//! Wave 3A (`proofs/SAL/Mvs/CowOwn*.lean`) proved that copy-on-write `Own<T>` boxes implement pure
//! mutable-value semantics on acyclic finite trees: a box is observationally its payload. So
//! `FIR` erases them: `Own<T>` is `T`, `own(x)` / `unbox(x)` / `unbox(take x)` / `deepClone(x)`
//! are `x`, and an `Own` `Drop` is a no-op (allocation failure is outside pure `FIR`, as for
//! `List` / `Bytes`). A recursive `choice` / `record` (`Node(left: Own<Tree>, ..)`) then names
//! itself (`FirType::Choice("Tree")`), and recursion over it is an ordinary [`FirExpr::Call`].
//!
//! Fail-closed limits: an `Own` box holding `Secret<T>` storage, a borrowed view or a runtime
//! handle; and a reachable record / choice without a finite all-zero value ([`FirExpr::Default`]:
//! tag 0, else the first variant, of a choice), which also rejects every non-inductive cycle (a
//! record or a single-variant choice that only contains itself). [`fir_recursive_types`] and
//! [`fir_owner_recursion`] let consumers without an inductive model (SMT, Quint) fail closed.

use super::expr::{Builder, Env, fir_type};
use super::lower::{FnCx, internal, unsupported};
use super::{FirChoice, FirError, FirExpr, FirFn, FirModule, FirRecord, FirType};
use crate::mir::secret_scrub::{SecretQual, mir_expr_qual, secret_box_payload, secret_own_box, type_holds_secret};
use crate::mir::{MirExpr, MirExprKind, MirField, MirPlace, MirType};
use crate::spec::SpecModule;
use std::collections::{BTreeMap, BTreeSet};

/// The erased `FIR` type of `Own<inner>`: `inner` itself, unless it is a view or a handle.
// @sace-calls fir_type
pub(super) fn fir_own_type(inner: &MirType) -> Result<FirType, String> {
    match inner {
        MirType::Slice(_) | MirType::StrSlice => Err("an `Own` box holding a borrowed view".to_string()),
        MirType::Handle | MirType::Container(..) | MirType::Bytes | MirType::String => Err("an `Own` box holding a runtime handle".to_string()),
        _ => fir_type(inner),
    }
}

/// Why an `Own` payload of type `ty` has no exact `FIR` value (a view or a runtime handle
/// anywhere inside it), cycle-safe over recursive records / choices.
fn own_payload_gap(spec: &SpecModule, ty: &MirType, seen: &mut BTreeSet<String>) -> Option<&'static str> {
    match ty {
        MirType::Slice(_) | MirType::StrSlice => Some("an `Own` box holding a borrowed view"),
        MirType::Handle | MirType::Container(..) | MirType::Bytes | MirType::String => Some("an `Own` box holding a runtime handle"),
        MirType::Array(e, _) | MirType::Own(e) => own_payload_gap(spec, e, seen),
        MirType::Record(n) if seen.insert(n.clone()) => {
            spec.mir.records.get(n).and_then(|r| r.fields.iter().find_map(|f| own_payload_gap(spec, &f.ty, seen)))
        }
        MirType::Choice(n) if seen.insert(n.clone()) => {
            spec.mir.choices.get(n).and_then(|c| c.variants.iter().flat_map(|v| &v.fields).find_map(|f| own_payload_gap(spec, &f.ty, seen)))
        }
        _ => None,
    }
}

// @sace-calls own_payload_gap
// @sace-calls type_holds_secret
/// Why a value of type `ty` (`secret`: secret-qualified) has no exact `FIR` value because of an
/// `Own` box in it, through arrays / views / containers: a payload holding `Secret<T>` storage, a
/// view or a runtime handle (a record / choice is checked by its own fields). The type-level
/// twin of [`FnCx::fir_own_expr`], so parameters, locals and fields fail closed like `own(x)`.
pub(super) fn fir_own_type_gap(spec: &SpecModule, ty: &MirType, secret: bool) -> Option<&'static str> {
    match ty {
        MirType::Own(e) if secret || type_holds_secret(&spec.mir, e) => Some("`Secret<T>` values in an `Own` box"),
        MirType::Own(e) => own_payload_gap(spec, e, &mut BTreeSet::new()),
        MirType::Array(e, _) | MirType::Slice(e) => fir_own_type_gap(spec, e, secret),
        MirType::Container(_, args) => args.iter().find_map(|a| fir_own_type_gap(spec, a, secret)),
        _ => None,
    }
}

impl FnCx<'_> {
    // @sace-calls own_payload_gap
    // @sace-calls fir_lower_expr
    // @sace-calls secret_box_payload
    // @sace-calls secret_own_box
    // @sace-calls mir_expr_qual
    // @sace-calls type_holds_secret
    // @sace-calls ty
    /// `own(x)`, `unbox(x)` / `unbox(take x)` or `deepClone(x)` (`e`, operand `x`): the value of
    /// `x` itself. A payload holding secret storage, a view or a runtime handle fails closed.
    pub(super) fn fir_own_expr(&mut self, e: &MirExpr, x: &MirExpr, b: &mut Builder, env: &mut Env) -> Result<FirExpr, FirError> {
        let (mir, scope) = (&self.spec.mir, self.seq_scope.as_str());
        let (payload, secret) = match &e.kind {
            MirExprKind::OwnNew(_) => (&x.ty, secret_box_payload(mir, scope, x)),
            MirExprKind::Unbox { .. } => (&e.ty, secret_own_box(mir, scope, x)),
            _ => (&x.ty, mir_expr_qual(mir, scope, x).has_secret()),
        };
        if secret || type_holds_secret(mir, payload) {
            return Err(unsupported(&self.fn_name, "`Secret<T>` values in an `Own` box"));
        }
        if let Some(gap) = own_payload_gap(self.spec, payload, &mut BTreeSet::new()) {
            return Err(unsupported(&self.fn_name, gap));
        }
        if self.ty(&e.ty)? != self.ty(&x.ty)? {
            return Err(internal(&self.fn_name, format!("`Own` erasure of {:?} as {:?}", x.ty, e.ty)));
        }
        self.fir_lower_expr(x, b, env)
    }

    // @sace-calls place_qual
    // @sace-calls has_secret
    // @sace-calls type_holds_secret
    /// A `Drop` of `place`: releasing `Own` boxes is a no-op on erased values, but a scrub of
    /// `Secret<T>` storage (recorded for the owner or the clause predicate being lowered) is not.
    pub(super) fn fir_drop(&self, place: &MirPlace) -> Result<(), FirError> {
        let mir = &self.spec.mir;
        let scrubbed = [&self.fn_name, &self.seq_scope].iter().any(|f| mir.scrubs.place_qual(f, &place.local, &place.fields).has_secret());
        if scrubbed || type_holds_secret(mir, &place.ty) {
            return Err(unsupported(&self.fn_name, "`Secret<T>` values"));
        }
        Ok(())
    }
}

/// The `FIR` fields of row `row` (a record's only row, or a choice's variant index) of type
/// `owner`; an `Own` box anywhere in a field (`Array<Own<Secret<Int>>, 2>`) holding `Secret<T>`
/// storage, a view or a runtime handle fails closed.
// @sace-calls fir_type
// @sace-calls fir_own_type_gap
pub(super) fn fir_fields_of(spec: &SpecModule, owner: &str, row: usize, fields: &[MirField]) -> Result<Vec<(String, FirType)>, FirError> {
    let quals = spec.mir.scrubs.fields.get(owner).and_then(|rows| rows.get(row));
    let mut out = Vec::with_capacity(fields.len());
    for (i, f) in fields.iter().enumerate() {
        let secret = quals.and_then(|q| q.get(i)).is_some_and(SecretQual::has_secret);
        if let Some(gap) = fir_own_type_gap(spec, &f.ty, secret) {
            return Err(unsupported(owner, gap));
        }
        out.push((f.name.clone(), fir_type(&f.ty).map_err(|e| unsupported(owner, e))?));
    }
    Ok(out)
}

/// The fields the all-zero value of record / choice `n` holds (tag 0, else the first variant).
fn fir_zero_fields<'m>(records: &'m BTreeMap<String, FirRecord>, choices: &'m BTreeMap<String, FirChoice>, n: &str) -> &'m [(String, FirType)] {
    match (records.get(n), choices.get(n)) {
        (Some(r), _) => &r.fields,
        (None, Some(c)) => c.variants.iter().find(|v| v.tag == 0).or_else(|| c.variants.first()).map_or(&[], |v| v.fields.as_slice()),
        (None, None) => &[],
    }
}

/// Cycle-guarded search for a record / choice whose all-zero value reaches itself.
struct ZeroWalk<'m> {
    records: &'m BTreeMap<String, FirRecord>,
    choices: &'m BTreeMap<String, FirChoice>,
    active: BTreeSet<String>,
    done: BTreeSet<String>,
}

impl ZeroWalk<'_> {
    // @sace-calls fir_zero_fields
    // @sace-calls zero_ty
    /// `Err(n)`: the all-zero value of `n` contains `n` again (it is infinite).
    fn zero_name(&mut self, n: &str) -> Result<(), String> {
        if self.done.contains(n) {
            return Ok(());
        }
        if !self.active.insert(n.to_string()) {
            return Err(n.to_string());
        }
        for (_, t) in fir_zero_fields(self.records, self.choices, n) {
            self.zero_ty(t)?;
        }
        self.active.remove(n);
        self.done.insert(n.to_string());
        Ok(())
    }

    // @sace-calls zero_name
    fn zero_ty(&mut self, t: &FirType) -> Result<(), String> {
        match t {
            FirType::Record(n) | FirType::Choice(n) => self.zero_name(n),
            FirType::Array(e, len) if *len > 0 => self.zero_ty(e),
            FirType::Tuple(ts) => ts.iter().try_for_each(|t| self.zero_ty(t)),
            _ => Ok(()),
        }
    }
}

// @sace-calls zero_name
/// Fails closed on a record / choice without a finite all-zero value: a recursive choice must
/// declare a non-recursive variant first, and a cycle through records alone has no value.
pub(super) fn fir_check_inductive(records: &BTreeMap<String, FirRecord>, choices: &BTreeMap<String, FirChoice>) -> Result<(), FirError> {
    let mut walk = ZeroWalk { records, choices, active: BTreeSet::new(), done: BTreeSet::new() };
    for n in records.keys().chain(choices.keys()) {
        walk.zero_name(n).map_err(|cyc| unsupported(&cyc, format!("recursive type `{cyc}` without a finite all-zero value (declare a non-recursive variant first)")))?;
    }
    Ok(())
}

/// Every record / choice name reachable from `roots` (their own names included).
fn fir_reach_names<'t>(fir: &FirModule, roots: impl IntoIterator<Item = &'t FirType>) -> BTreeSet<String> {
    let mut work: Vec<FirType> = roots.into_iter().cloned().collect();
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        match t {
            FirType::Record(n) | FirType::Choice(n) if seen.insert(n.clone()) => {
                work.extend(fir.records.get(&n).into_iter().flat_map(|r| r.fields.iter().map(|(_, t)| t.clone())));
                work.extend(fir.choices.get(&n).into_iter().flat_map(|c| c.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t.clone()))));
            }
            FirType::Array(e, _) | FirType::Slice(e) | FirType::List(e) => work.push(*e),
            FirType::Tuple(ts) => work.extend(ts),
            _ => {}
        }
    }
    seen
}

// @sace-calls fir_reach_names
/// The records / choices of `fir` that reach themselves through their field types (a
/// `Node(left: Own<Tree>, ..)` erased to `Tree`, or a mutually recursive pair).
#[must_use]
pub fn fir_recursive_types(fir: &FirModule) -> BTreeSet<String> {
    let fields = |n: &String| -> Vec<FirType> {
        let rec = fir.records.get(n).into_iter().flat_map(|r| r.fields.iter().map(|(_, t)| t.clone()));
        rec.chain(fir.choices.get(n).into_iter().flat_map(|c| c.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t.clone())))).collect()
    };
    fir.records.keys().chain(fir.choices.keys()).filter(|n| fir_reach_names(fir, &fields(n)).contains(*n)).cloned().collect()
}

/// Every function `f` calls from its body or clauses (`Call` and `Requires` targets), with an
/// explicit stack: a chain of thousands of statements never grows the Rust stack.
// @sace-calls for_each_child
fn fir_direct_callees(f: &FirFn) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut stack: Vec<&FirExpr> = vec![&f.body];
    stack.extend(f.requires.iter().chain(&f.ensures).map(|c| &c.body));
    while let Some(e) = stack.pop() {
        if let FirExpr::Call { callee, .. } | FirExpr::Requires { callee, .. } = e {
            out.insert(callee.clone());
        }
        e.for_each_child(&mut |child| stack.push(child));
    }
    out
}

// @sace-calls fir_recursive_types
// @sace-calls fir_reach_names
// @sace-calls fir_direct_callees
// @sace-calls fir_collect_types
// @sace-calls as_fn_shell
// @sace-calls fir_calls_reach
/// Why function or law `owner` needs an inductive model (`None`: it needs none): it, or a
/// function it transitively calls, uses a recursive record / choice or lies on a call cycle.
#[must_use]
pub fn fir_owner_recursion(fir: &FirModule, owner: &str) -> Option<String> {
    let shell;
    let root = match fir.function(owner) {
        Some(f) => f,
        None => {
            shell = fir.law(owner)?.as_fn_shell();
            &shell
        }
    };
    let recursive = fir_recursive_types(fir);
    let mut calls: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    let mut work = vec![root];
    while let Some(f) = work.pop() {
        if calls.contains_key(&f.name) {
            continue;
        }
        let mut types = vec![f.ret.clone()];
        types.extend(f.params.iter().map(|p| p.bind.ty.clone()));
        super::print::fir_collect_types(f, &mut types);
        if let Some(t) = fir_reach_names(fir, &types).intersection(&recursive).next() {
            return Some(format!("`{}` uses the recursive type `{t}`", f.name));
        }
        let callees = fir_direct_callees(f);
        work.extend(callees.iter().filter_map(|c| fir.function(c)));
        calls.insert(f.name.clone(), callees);
    }
    calls.keys().find(|f| fir_calls_reach(&calls, f)).map(|f| format!("`{f}` is recursive (it reaches itself through its calls)"))
}

/// `true` if `f` reaches itself through the call graph `calls`.
fn fir_calls_reach(calls: &BTreeMap<String, BTreeSet<String>>, f: &str) -> bool {
    let mut work: Vec<&String> = calls.get(f).into_iter().flatten().collect();
    let mut seen = BTreeSet::new();
    while let Some(g) = work.pop() {
        if g == f {
            return true;
        }
        if seen.insert(g) {
            work.extend(calls.get(g).into_iter().flatten());
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::{FirChoice, FirRecord, FirType, fir_check_inductive};
    use crate::fir::FirVariant;
    use std::collections::BTreeMap;

    fn choice(name: &str, variants: Vec<(&str, Vec<FirType>)>) -> (String, FirChoice) {
        let variants = (0..).zip(variants).map(|(tag, (v, fs))| FirVariant { name: v.to_string(), tag, fields: fs.into_iter().enumerate().map(|(i, t)| (format!("f{i}"), t)).collect() });
        (name.to_string(), FirChoice { name: name.to_string(), variants: variants.collect() })
    }

    #[test]
    fn only_inductive_types_with_a_finite_zero_pass() {
        let tree = || FirType::Choice("Tree".to_string());
        let ok: BTreeMap<_, _> = [choice("Tree", vec![("Leaf", vec![]), ("Node", vec![tree(), tree()])])].into();
        assert!(fir_check_inductive(&BTreeMap::new(), &ok).is_ok());
        let node_first: BTreeMap<_, _> = [choice("Tree", vec![("Node", vec![tree(), tree()]), ("Leaf", vec![])])].into();
        assert!(fir_check_inductive(&BTreeMap::new(), &node_first).is_err(), "an infinite all-zero value fails closed");
        let r = FirRecord { name: "R".to_string(), fields: vec![("next".to_string(), FirType::Record("R".to_string()))] };
        assert!(fir_check_inductive(&[("R".to_string(), r)].into(), &BTreeMap::new()).is_err(), "a record cycle has no value");
        let empty = FirRecord { name: "E".to_string(), fields: vec![("xs".to_string(), FirType::Array(Box::new(FirType::Record("E".to_string())), 0))] };
        assert!(fir_check_inductive(&[("E".to_string(), empty)].into(), &BTreeMap::new()).is_ok(), "an empty array holds no element");
    }
}
