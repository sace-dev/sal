//! `Secret<T>` scrub contract shared by every backend (SAL 1.1.4 Track C, see
//! `docs/design/SAL_1_1_4_SECRET_AND_TOOLING.md`). `Secret` is a semantic qualifier, never a
//! representation: lowering resolves `Secret<T>` to the [`MirType`] of `T` and records where the
//! wrappers sat as [`SecretQual`]s in [`MirModule::scrubs`] (record / choice fields, then each
//! function's result and bindings). [`scrub_plan`] decides which bytes and runtime buffers of a
//! value `CryptoSecret.lean`'s `secret_scrubbed_on_drop` / `secret_scrubbed_on_reclaim` cover;
//! [`drop_scrub`] flattens it into the one ordered [`ScrubOpPlan`] every scrubbing backend runs
//! at a `Drop`. Unscrubbable secrets ([`secret_scrub_gap`]) fail closed.

use super::ast_helpers::unwrap_unit_alias;
use super::{MirExpr, MirExprKind, MirField, MirModule, MirPlace, MirType};
use planner::Planner;
use sal_core::ast::{ChoiceDecl, RecordDecl, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

mod lower;
mod ops;
mod planner;
mod temps;

pub use ops::{ScrubGuard, ScrubOp, ScrubOpPlan, ScrubPath};
pub(super) use temps::scrub_temps;

/// `Secret` qualifiers layered over a representation [`MirType`] of the same shape.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum SecretQual {
    /// No `Secret` wrapper here or below (a record / choice keeps its own [`ScrubTable::fields`]).
    #[default]
    Plain,
    /// `Secret<T>`, with the qualifiers of `T`.
    Secret(Box<SecretQual>),
    /// Element (`Array` / `Own` / `Slice`) or type-argument (`Container`) qualifiers, not all plain.
    Args(Vec<SecretQual>),
}

static PLAIN: SecretQual = SecretQual::Plain;

impl SecretQual {
    /// `args` as one qualifier (`Plain` unless some argument holds a `Secret`).
    #[must_use]
    pub fn from_args(args: Vec<Self>) -> Self {
        if args.iter().all(|a| *a == Self::Plain) { Self::Plain } else { Self::Args(args) }
    }

    // @sace-calls into_secret
    // @sace-calls project_elem
    /// The qualifiers of element / argument `i` (an `Array` / `Own` / `Slice` element is
    /// argument 0). An outer `Secret` stays on it: an element of a `Secret<Array<T, N>>` and the
    /// payload of a `Secret<Own<T>>` are secret too.
    #[must_use]
    pub fn project_elem(&self, i: usize) -> Self {
        match self {
            Self::Plain => Self::Plain,
            Self::Secret(inner) => inner.project_elem(i).into_secret(),
            Self::Args(args) => args.get(i).cloned().unwrap_or_default(),
        }
    }

    // @sace-calls qual_row
    // @sace-calls into_secret
    /// The qualifiers of field `field` of a record `ty` value qualified by `self`: the field's
    /// declared qualifiers, under the outer `Secret` of `self` when it has one (`rec.arr` of a
    /// `rec: Secret<Holder>` is secret).
    #[must_use]
    pub fn project_field(&self, mir: &MirModule, ty: &MirType, field: &str) -> Self {
        let MirType::Record(n) = ty else { return Self::Plain };
        let fields = mir.records.get(n).map_or(&[][..], |r| r.fields.as_slice());
        let declared = mir.scrubs.qual_row(n, 0, fields).find(|(f, _)| f.name == field).map_or(Self::Plain, |(_, q)| q.clone());
        if matches!(self, Self::Secret(_)) { declared.into_secret() } else { declared }
    }

    /// `Secret<self>`, without stacking a second wrapper on an already `Secret` qualifier.
    #[must_use]
    pub fn into_secret(self) -> Self {
        match self {
            Self::Secret(_) => self,
            other => Self::Secret(Box::new(other)),
        }
    }

    /// `true` if a `Secret` wrapper sits here or below.
    #[must_use]
    pub fn has_secret(&self) -> bool {
        *self != Self::Plain
    }
}

/// Secret facts recorded by lowering (empty for a module that holds no secret).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ScrubTable {
    /// Field qualifiers of each record / choice declaring a secret field: one row per variant
    /// (a record has one), one entry per field.
    pub fields: BTreeMap<String, Vec<Vec<SecretQual>>>,
    /// Secret qualifiers of each function that returns or binds a secret.
    pub fns: BTreeMap<String, FnSecrets>,
}

/// Secret qualifiers of one function: its result, and each secret local (empty field path) or
/// overwritten secret field place, by local then field path.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FnSecrets {
    pub ret: SecretQual,
    pub places: BTreeMap<String, BTreeMap<Vec<String>, SecretQual>>,
}

impl ScrubTable {
    /// Qualifiers of the result of function `func`.
    #[must_use]
    pub fn ret_qual(&self, func: &str) -> &SecretQual {
        self.fns.get(func).map_or(&PLAIN, |f| &f.ret)
    }

    /// Qualifiers of place `local.fields..` in function `func`.
    #[must_use]
    pub fn place_qual(&self, func: &str, local: &str, fields: &[String]) -> &SecretQual {
        self.fns.get(func).and_then(|f| f.places.get(local)).and_then(|p| p.get(fields)).unwrap_or(&PLAIN)
    }

    /// Every field of variant row `row` of record / choice `name`, with its qualifiers.
    fn qual_row<'m>(&'m self, name: &str, row: usize, fields: &'m [MirField]) -> impl Iterator<Item = (&'m MirField, &'m SecretQual)> {
        let quals = self.fields.get(name).and_then(|rows| rows.get(row));
        fields.iter().enumerate().map(move |(i, f)| (f, quals.and_then(|q| q.get(i)).unwrap_or(&PLAIN)))
    }
    /// Record the function return qualifier on every `$rv` / `$ret.scrub` local parking its result.
    pub(crate) fn register_ret_temps(&mut self, func: &str, locals: impl IntoIterator<Item = String>) {
        let qual = self.ret_qual(func).clone();
        if !qual.has_secret() {
            return;
        }
        let mut locals = locals.into_iter().peekable();
        if locals.peek().is_none() {
            return;
        }
        let places = &mut self.fns.entry(func.to_string()).or_default().places;
        for local in locals {
            places.entry(local).or_default().insert(Vec::new(), qual.clone());
        }
    }
}

/// Runtime buffer behind a secret 8-byte handle.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SecretHandleKind {
    String,
    Bytes,
}

impl SecretHandleKind {
    /// The `void (i64)` runtime entry point that scrubs a buffer of this kind.
    #[must_use]
    pub const fn scrub_symbol(self) -> &'static str {
        match self {
            Self::String => "sal_rt_secret_scrub_str",
            Self::Bytes => "sal_rt_secret_scrub_bytes",
        }
    }
}

/// What must be zeroed, structurally, before a secret-holding value's storage dies
/// ([`ScrubOpPlan::new`] flattens it into backend steps).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ScrubTarget {
    /// Volatile-zero `bytes` bytes at the value's address (`align` = alignment of that address).
    StackBytes { bytes: u32, align: u32 },
    /// Runtime-scrub the heap buffer behind the handle, then volatile-zero the 8-byte handle slot.
    HandleBuffer { kind: SecretHandleKind },
    /// Apply `payload` (offsets relative to the box payload) inside the `Own` box before freeing it.
    OwnBox { payload: Box<ScrubTarget> },
    /// Flat field list: handle and box fields first (by offset), then coalesced byte ranges.
    AggregateFields(Vec<ScrubField>),
}

/// One flat [`ScrubTarget::AggregateFields`] entry (`target` is never `AggregateFields`). Its
/// `guards` must all match; only handle / box fields inside choice variants carry them (byte
/// ranges of a dead value are always zeroed, inactive variants included).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScrubField {
    pub offset: u32,
    pub guards: Vec<TagGuard>,
    pub target: ScrubTarget,
}

/// "The choice whose `tag_bytes`-wide tag sits at `tag_offset` currently holds variant `tag`".
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TagGuard {
    pub tag_offset: u32,
    pub tag_bytes: u32,
    pub tag: i64,
}

// @sace-calls holds
/// `true` if values of `ty` hold a `Secret` field (through records, choices, arrays, `Own`, views).
#[must_use]
pub fn type_holds_secret(mir: &MirModule, ty: &MirType) -> bool {
    holds(mir, ty, &PLAIN, &mut BTreeSet::new())
}

// @sace-calls holds
fn holds(mir: &MirModule, ty: &MirType, qual: &SecretQual, seen: &mut BTreeSet<String>) -> bool {
    match ty {
        _ if qual.has_secret() => true,
        MirType::Array(e, _) | MirType::Own(e) | MirType::Slice(e) => holds(mir, e, &PLAIN, seen),
        MirType::Container(_, args) => args.iter().any(|a| holds(mir, a, &PLAIN, seen)),
        MirType::Record(n) if seen.insert(n.clone()) => {
            mir.records.get(n).is_some_and(|r| mir.scrubs.qual_row(n, 0, &r.fields).any(|(f, q)| holds(mir, &f.ty, q, seen)))
        }
        MirType::Choice(n) if seen.insert(n.clone()) => mir.choices.get(n).is_some_and(|c| {
            (0..).zip(&c.variants).any(|(row, v)| mir.scrubs.qual_row(n, row, &v.fields).any(|(f, q)| holds(mir, &f.ty, q, seen)))
        }),
        _ => false,
    }
}

// @sace-calls plan
/// The scrub obligation of a `ty` value qualified by `qual`, or `None` when it owns no secret storage.
#[must_use]
pub fn scrub_plan(mir: &MirModule, ty: &MirType, qual: &SecretQual) -> Option<ScrubTarget> {
    plan(mir, ty, qual).ok().flatten()
}

// @sace-calls plan
/// Why a secret reachable from `ty` / `qual` cannot be scrubbed (the function is then rejected).
#[must_use]
pub fn secret_scrub_gap(mir: &MirModule, ty: &MirType, qual: &SecretQual) -> Option<String> {
    plan(mir, ty, qual).err()
}

// @sace-calls scrub_plan
// @sace-calls new
/// The ordered scrub steps of `Drop(place)` in function `func`, or `None` for a place without
/// secret storage (a plain `Own` release).
#[must_use]
pub fn drop_scrub(mir: &MirModule, func: &str, place: &MirPlace) -> Option<ScrubOpPlan> {
    let target = scrub_plan(mir, &place.ty, mir.scrubs.place_qual(func, &place.local, &place.fields))?;
    Some(ScrubOpPlan::new(&target, mir.needs_drop(&place.ty)))
}

// @sace-calls place_qual
// @sace-calls ret_qual
// @sace-calls expr_qual
/// Qualifiers of the value `e` evaluates to in function `func`, as lowering recorded them
/// (see `expr_qual`). Backends read it where no binding names the value.
#[must_use]
pub fn mir_expr_qual(mir: &MirModule, func: &str, e: &MirExpr) -> SecretQual {
    expr_qual(mir, e, &|n| mir.scrubs.place_qual(func, n, &[]).clone(), &|callee| mir.scrubs.ret_qual(callee).clone())
}

/// Qualifiers of a local (by name) or of a callee's result (by callee name).
type QualOf<'a> = &'a dyn Fn(&str) -> SecretQual;

// @sace-calls project_field
// @sace-calls project_elem
// @sace-calls from_args
// @sace-calls literal_qual
// @sace-calls expr_qual
/// The one qualifier rule of an expression, shared by lowering (`FnLower::expr_qual`, over the
/// bindings it has recorded so far) and backends ([`mir_expr_qual`]): a local's (`local`), a
/// callee result's (`ret`), a field / element / payload of those (an outer `Secret` kept), a
/// box or array literal of them, a record / variant literal carrying a `Secret` its declared
/// fields do not; computed values are plain.
fn expr_qual(mir: &MirModule, e: &MirExpr, local: QualOf<'_>, ret: QualOf<'_>) -> SecretQual {
    let of = |x: &MirExpr| expr_qual(mir, x, local, ret);
    match &e.kind {
        MirExprKind::Local(n) => local(n),
        MirExprKind::Field { base, field } => of(base).project_field(mir, &base.ty, field),
        MirExprKind::Call { callee, .. } => ret(callee),
        MirExprKind::ArrayGet { array: inner, .. } | MirExprKind::Unbox { boxed: inner, .. } => of(inner).project_elem(0),
        MirExprKind::DeepClone(inner) => of(inner),
        MirExprKind::OwnNew(inner) => SecretQual::from_args(vec![of(inner)]),
        MirExprKind::ArrayLit(elems) => SecretQual::from_args(vec![elems.iter().map(&of).find(SecretQual::has_secret).unwrap_or_default()]),
        MirExprKind::Record { name, fields } => literal_qual(mir, name, None, fields, &of),
        MirExprKind::Variant { choice, tag, fields } => literal_qual(mir, choice, Some(*tag), fields, &of),
        _ => SecretQual::Plain,
    }
}

// @sace-calls qual_row
// @sace-calls has_secret
/// A literal of record `name` (`tag` `None`) or of variant `tag` of choice `name` is `Secret`
/// as a whole when some field value carries a `Secret` its declared field qualifiers do not
/// (a payload whose wrapper mono erased): the field tables cannot place it any finer.
fn literal_qual(mir: &MirModule, name: &str, tag: Option<i64>, fields: &[(String, MirExpr)], of: &dyn Fn(&MirExpr) -> SecretQual) -> SecretQual {
    let decl = match tag {
        None => mir.records.get(name).map(|r| (0, r.fields.as_slice())),
        Some(t) => mir.choices.get(name).and_then(|c| (0..).zip(&c.variants).find(|(_, v)| v.tag == t)).map(|(row, v)| (row, v.fields.as_slice())),
    };
    let (row, decl) = decl.unwrap_or((0, &[]));
    let declared: Vec<(&MirField, &SecretQual)> = mir.scrubs.qual_row(name, row, decl).collect();
    let uncovered = fields.iter().any(|(field, value)| {
        let q = of(value);
        let d = declared.iter().find(|(f, _)| f.name == *field).map(|(_, d)| *d);
        q.has_secret() && !matches!(d, Some(SecretQual::Secret(_))) && d != Some(&q)
    });
    if uncovered { SecretQual::Secret(Box::default()) } else { SecretQual::Plain }
}

// @sace-calls scrub_plan
// @sace-calls zeroing
/// The zeroing steps (no buffer release) for a dead copy of a `ty` value qualified by `qual`,
/// or `None` when it holds no secret bytes or handle slots: what a backend runs on a staging
/// buffer it filled with a secret (`own` / `unbox` words, an `arraySet` element).
#[must_use]
pub fn zeroing_scrub(mir: &MirModule, ty: &MirType, qual: &SecretQual) -> Option<ScrubOpPlan> {
    let plan = ScrubOpPlan::zeroing(&scrub_plan(mir, ty, qual)?);
    plan.zeroes_storage().then_some(plan)
}

// @sace-calls zeroing_scrub
// @sace-calls place_qual
/// `Return(value)` of an aggregate secret local in function `func`: the zeroing steps a
/// backend runs on that local once its bytes are copied to the caller's result slot.
#[must_use]
pub fn return_scrub(mir: &MirModule, func: &str, value: &MirExpr) -> Option<ScrubOpPlan> {
    match &value.kind {
        MirExprKind::Local(n) if value.ty.is_aggregate() => zeroing_scrub(mir, &value.ty, mir.scrubs.place_qual(func, n, &[])),
        _ => None,
    }
}

// @sace-calls zeroing_scrub
// @sace-calls place_value_qual
// @sace-calls project_elem
/// `arraySet` / `sliceSet` into the array or slice at `place` of `f`: the zeroing steps of the
/// overwritten aggregate element (run on the slot *before* the new value is stored, so a
/// shorter variant never leaves the old payload behind), or `None` for a plain element.
#[must_use]
pub fn elem_scrub(mir: &MirModule, f: &super::MirFunction, place: &MirPlace) -> Option<ScrubOpPlan> {
    let (MirType::Array(elem, _) | MirType::Slice(elem)) = &place.ty else { return None };
    if !elem.is_aggregate() {
        return None;
    }
    zeroing_scrub(mir, elem, &place_value_qual(mir, f, place).project_elem(0))
}

// @sace-calls place_qual
// @sace-calls project_field
// @sace-calls record_field
// @sace-calls local_type
/// Qualifiers of the value at `place` in `f`: a recorded place's, else its root local's
/// projected through the record field tables (an outer `Secret` kept).
#[must_use]
pub fn place_value_qual(mir: &MirModule, f: &super::MirFunction, place: &MirPlace) -> SecretQual {
    let recorded = mir.scrubs.place_qual(&f.name, &place.local, &place.fields);
    if recorded.has_secret() || place.fields.is_empty() {
        return recorded.clone();
    }
    let mut ty = temps::local_type(f, &place.local);
    let mut qual = mir.scrubs.place_qual(&f.name, &place.local, &[]).clone();
    for field in &place.fields {
        let Some(cur) = ty else { return SecretQual::Plain };
        qual = qual.project_field(mir, &cur, field);
        ty = mir.record_field(&cur, field).map(|f| f.ty.clone());
    }
    qual
}

// @sace-calls place_qual
// @sace-calls local_type
// @sace-calls scrub_plan
/// `true` if local `name` of `f` holds secret storage: read from [`MirModule::scrubs`]
/// directly, so a secret no `Drop` names (moved out by `return k`) still counts. A backend
/// keeps such a local in writable, scrubbable storage (never a read-only constant).
#[must_use]
pub fn is_secret_local(mir: &MirModule, f: &super::MirFunction, name: &str) -> bool {
    if mir.scrubs.fields.is_empty() && !mir.scrubs.fns.contains_key(&f.name) {
        return false;
    }
    temps::local_type(f, name).is_some_and(|ty| scrub_plan(mir, &ty, mir.scrubs.place_qual(&f.name, name, &[])).is_some())
}

// @sace-calls scrub_plan
/// `true` if an `Own` value of type `ty` qualified by `qual` is a box holding secret storage.
fn box_secret(mir: &MirModule, ty: &MirType, qual: &SecretQual) -> bool {
    matches!(ty, MirType::Own(_)) && matches!(scrub_plan(mir, ty, qual), Some(ScrubTarget::OwnBox { .. }))
}

// @sace-calls mir_expr_qual
// @sace-calls box_secret
/// `true` if `e` (an `Own` handle in function `func`) names a box whose payload holds secret
/// storage: a consuming `unbox(take ..)` marks it with `sal_rt_own_scrub` (zeroing its words)
/// before it frees it.
#[must_use]
pub fn secret_own_box(mir: &MirModule, func: &str, e: &MirExpr) -> bool {
    box_secret(mir, &e.ty, &mir_expr_qual(mir, func, e))
}

// @sace-calls mir_expr_qual
// @sace-calls from_args
// @sace-calls box_secret
/// `true` if `own(payload)` in function `func` allocates a box holding secret storage: it is
/// marked with `sal_rt_own_scrub` right after `sal_rt_own_new` (before its words are written),
/// so every later release of it (drop, `unbox`, overwrite, trap reclamation) zeroes it.
#[must_use]
pub fn secret_box_payload(mir: &MirModule, func: &str, payload: &MirExpr) -> bool {
    let qual = SecretQual::from_args(vec![mir_expr_qual(mir, func, payload)]);
    box_secret(mir, &MirType::Own(Box::new(payload.ty.clone())), &qual)
}

// @sace-calls new
// @sace-calls walk
// @sace-calls finish
fn plan(mir: &MirModule, ty: &MirType, qual: &SecretQual) -> Result<Option<ScrubTarget>, String> {
    let mut planner = Planner::new(mir, Vec::new());
    planner.walk(ty, qual, 0, false, &[])?;
    Ok(planner.finish(ty))
}

// @sace-calls unwrap_unit_alias
// @sace-calls type_qual
// @sace-calls from_args
/// Qualifiers of source type `ty`, through `unit` aliases (mirrors `ModuleCtx::resolve`, which
/// rejects a path of more than 32 alias expansions first; `depth` counts them).
pub(super) fn type_qual(ty: &TypeExpr, units: &BTreeMap<String, TypeExpr>, depth: usize) -> SecretQual {
    use sal_core::builtins::types::{INDIRECTION, generic_arity, has_flag};
    let depth = depth + usize::from(matches!(ty, TypeExpr::Named(n) if units.contains_key(n)));
    match unwrap_unit_alias(ty, units) {
        _ if depth > 32 => SecretQual::Plain,
        TypeExpr::Generic { name, args } => {
            let mut quals: Vec<SecretQual> = args.iter().map(|a| type_qual(a, units, depth)).collect();
            if name == "Secret" && quals.len() == 1 {
                SecretQual::Secret(Box::new(quals.pop().unwrap_or_default()))
            } else if has_flag(name, INDIRECTION) && generic_arity(name) == Some(Some(quals.len())) {
                SecretQual::from_args(quals)
            } else {
                SecretQual::Plain
            }
        }
        TypeExpr::Array { elem, .. } => SecretQual::from_args(vec![type_qual(elem, units, depth)]),
        TypeExpr::Named(_) | TypeExpr::Fn { .. } => SecretQual::Plain,
    }
}

// @sace-calls type_qual
/// [`ScrubTable::fields`] of the declared records and choices.
pub(super) fn secret_fields(
    records: &BTreeMap<String, RecordDecl>,
    choices: &BTreeMap<String, ChoiceDecl>,
    units: &BTreeMap<String, TypeExpr>,
) -> BTreeMap<String, Vec<Vec<SecretQual>>> {
    let quals_of = |fields: &[sal_core::ast::Field]| fields.iter().map(|f| type_qual(&f.ty, units, 0)).collect::<Vec<_>>();
    let rows = records.iter().map(|(n, r)| (n, vec![quals_of(&r.fields)]));
    let rows = rows.chain(choices.iter().map(|(n, c)| (n, c.variants.iter().map(|v| quals_of(&v.fields)).collect())));
    rows.filter(|(_, rows)| rows.iter().flatten().any(SecretQual::has_secret)).map(|(n, rows)| (n.clone(), rows)).collect()
}

#[cfg(test)]
mod tests;
