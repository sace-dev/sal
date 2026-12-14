//! Deterministic counterexample shrinking.
//!
//! Shrinking walks the failing values field by field (parameters left to right, pre-order) and
//! repeats full passes until nothing simplifies or the probe budget runs out:
//!
//! * `Bool`: `true -> false`;
//! * integers: try `0`, then the positive `-x` for a negative `x`, then bisect the magnitude
//!   toward `0` (halving, ending on the `±1` neighbour), so a monotone bug such as `x >= 17`
//!   shrinks to exactly `x = 17`;
//! * choices: try every earlier variant (declaration order) with its simplest fields, then
//!   shrink the selected variant's fields.
//!
//! A candidate is accepted only if it fails with the *same* [`ExecOutcome`] (trap code and
//! site), so shrinking never slips from one bug into a different one.

use crate::generate::nth_value;
use crate::value::{PropValue, encode_words};
use crate::{CaseExecutor, ExecOutcome, PropLaw, PropShape};

/// Default shrink probe budget.
pub const DEFAULT_MAX_SHRINK_PROBES: u32 = 1000;

/// A shrunk counterexample.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShrinkResult {
    pub values: Vec<PropValue>,
    /// Accepted simplifications.
    pub steps: u32,
    /// Executed candidates (at most the budget).
    pub probes: u32,
}

struct Shrinker<'e, 'l> {
    exec: &'e mut dyn CaseExecutor,
    law: PropLaw<'l>,
    shapes: Vec<PropShape>,
    target: ExecOutcome,
    current: Vec<PropValue>,
    steps: u32,
    probes: u32,
    max_probes: u32,
}

/// Path of a node: parameter index, then field / element indices.
type ValuePath = Vec<usize>;

fn prop_children(value: &PropValue) -> Option<Vec<&PropValue>> {
    match value {
        PropValue::Record(_, fields) | PropValue::Choice(_, _, _, fields) => Some(fields.iter().map(|(_, v)| v).collect()),
        PropValue::Array(items) | PropValue::Slice(items) => Some(items.iter().collect()),
        _ => None,
    }
}

// @sace-calls prop_children
/// Every `Bool`, integer and choice node of `values`, in pre-order.
fn prop_leaf_paths(values: &[PropValue]) -> Vec<ValuePath> {
    fn walk(value: &PropValue, path: &mut ValuePath, out: &mut Vec<ValuePath>) {
        if matches!(value, PropValue::Bool(_) | PropValue::Int(..) | PropValue::Choice(..) | PropValue::Slice(_)) {
            out.push(path.clone());
        }
        for (i, child) in prop_children(value).unwrap_or_default().into_iter().enumerate() {
            path.push(i);
            walk(child, path, out);
            path.pop();
        }
    }
    let mut out = Vec::new();
    for (i, v) in values.iter().enumerate() {
        walk(v, &mut vec![i], &mut out);
    }
    out
}

fn prop_node_mut<'v>(values: &'v mut [PropValue], path: &[usize]) -> Option<&'v mut PropValue> {
    let (first, rest) = path.split_first()?;
    let mut node = values.get_mut(*first)?;
    for i in rest {
        node = match node {
            PropValue::Record(_, fields) | PropValue::Choice(_, _, _, fields) => &mut fields.get_mut(*i)?.1,
            PropValue::Array(items) | PropValue::Slice(items) => items.get_mut(*i)?,
            _ => return None,
        };
    }
    Some(node)
}

/// The shape of the node at `path` (a choice field's shape follows the selected variant).
fn prop_shape_at_path<'s>(shapes: &'s [PropShape], values: &[PropValue], path: &[usize]) -> Option<&'s PropShape> {
    let (first, rest) = path.split_first()?;
    let (mut shape, mut node) = (shapes.get(*first)?, values.get(*first)?);
    for i in rest {
        (shape, node) = match (shape, node) {
            (PropShape::Record { fields, .. }, PropValue::Record(_, values)) => (&fields.get(*i)?.1, &values.get(*i)?.1),
            (PropShape::Choice { variants, .. }, PropValue::Choice(_, _, tag, values)) => {
                let variant = variants.iter().find(|v| v.tag == *tag)?;
                (&variant.fields.get(*i)?.1, &values.get(*i)?.1)
            }
            (PropShape::Array(elem, _), PropValue::Array(items))
            | (PropShape::Slice(elem, _), PropValue::Slice(items)) => (elem.as_ref(), items.get(*i)?),
            _ => return None,
        };
    }
    Some(shape)
}

impl Shrinker<'_, '_> {
    // @sace-calls encode_words
    // @sace-calls run_law
    // @sace-calls prop_node_mut
    /// Runs the current values with `path` replaced by `candidate`; on the same failure the
    /// candidate is kept (`true`).
    fn try_candidate(&mut self, path: &[usize], candidate: PropValue) -> bool {
        if self.probes >= self.max_probes {
            return false;
        }
        let mut trial = self.current.clone();
        let Some(slot) = prop_node_mut(&mut trial, path) else { return false };
        *slot = candidate;
        self.probes += 1;
        let words = encode_words(&self.shapes, &trial);
        if self.exec.run_law(self.law.name, &words) != self.target {
            return false;
        }
        self.current = trial;
        self.steps += 1;
        true
    }

    // @sace-calls try_candidate
    /// Shrinks an integer node toward zero (see the module docs).
    fn shrink_int(&mut self, path: &[usize], v: i128, w: sal_core::numeric::IntWidth) {
        if v == 0 || self.try_candidate(path, PropValue::Int(0, w)) {
            return;
        }
        if w == sal_core::numeric::IntWidth::UInt128 {
            let (mut lo, mut hi) = (0, v.cast_unsigned());
            while hi - lo > 1 {
                let mid = lo.midpoint(hi);
                if self.try_candidate(path, PropValue::Int(mid.cast_signed(), w)) {
                    hi = mid;
                } else {
                    lo = mid;
                }
            }
            return;
        }
        let mut v = v;
        if v != i128::MIN && v < 0 && w.in_range(-v) && self.try_candidate(path, PropValue::Int(-v, w)) {
            v = -v;
        }
        let sign = v.signum();
        let (mut lo, mut hi) = (0i128, v.saturating_abs());
        while hi - lo > 1 {
            let mid = lo + (hi - lo) / 2;
            if self.try_candidate(path, PropValue::Int(sign * mid, w)) {
                hi = mid;
            } else {
                lo = mid;
            }
        }
    }

    // @sace-calls prop_shape_at_path
    // @sace-calls prop_node_mut
    // @sace-calls try_candidate
    // @sace-calls shrink_int
    // @sace-calls nth_value
    /// Simplifies the node at `path`, if it still exists.
    fn shrink_at(&mut self, path: &[usize]) {
        let Some(shape) = prop_shape_at_path(&self.shapes, &self.current, path).cloned() else { return };
        let Some(node) = prop_node_mut(&mut self.current, path).cloned() else { return };
        match (node, &shape) {
            (PropValue::Bool(true), _) => {
                self.try_candidate(path, PropValue::Bool(false));
            }
            (PropValue::Int(v, w), _) => self.shrink_int(path, v, w),
            (PropValue::Choice(choice, _, tag, _), PropShape::Choice { variants, .. }) => {
                let current = variants.iter().position(|v| v.tag == tag).unwrap_or(0);
                for v in variants.iter().take(current) {
                    let fields = v.fields.iter().map(|(n, s)| (n.clone(), nth_value(s, 0))).collect();
                    if self.try_candidate(path, PropValue::Choice(choice.clone(), v.name.clone(), v.tag, fields)) {
                        break;
                    }
                }
            }
            (PropValue::Slice(items), _) if !items.is_empty() => {
                if self.try_candidate(path, PropValue::Slice(Vec::new())) {
                    return;
                }
                let mut cur = items;
                if cur.len() >= 2 {
                    let mid = cur.len() / 2;
                    if self.try_candidate(path, PropValue::Slice(cur[..mid].to_vec())) {
                        cur = cur[..mid].to_vec();
                    } else if self.try_candidate(path, PropValue::Slice(cur[mid..].to_vec())) {
                        cur = cur[mid..].to_vec();
                    }
                }
                let mut i = 0;
                while i < cur.len() && self.probes < self.max_probes {
                    let mut next = cur.clone();
                    next.remove(i);
                    if self.try_candidate(path, PropValue::Slice(next.clone())) {
                        cur = next;
                    } else {
                        i += 1;
                    }
                }
            }
            _ => {}
        }
    }
}

// @sace-calls shrink_at
// @sace-calls prop_leaf_paths
/// Shrinks a failing case of `law` that failed with `target`, probing at most `max_probes`
/// candidates. The result always still fails with `target` (it is `values` when nothing
/// simpler does).
pub fn shrink_failure(
    exec: &mut dyn CaseExecutor,
    law: &PropLaw<'_>,
    values: Vec<PropValue>,
    target: ExecOutcome,
    max_probes: u32,
) -> ShrinkResult {
    let mut s = Shrinker { exec, law: *law, shapes: law.shapes(), target, current: values, steps: 0, probes: 0, max_probes };
    loop {
        let before = s.steps;
        for path in prop_leaf_paths(&s.current) {
            if s.probes >= s.max_probes {
                break;
            }
            s.shrink_at(&path);
        }
        if s.steps == before || s.probes >= s.max_probes {
            break;
        }
    }
    ShrinkResult { values: s.current, steps: s.steps, probes: s.probes }
}
