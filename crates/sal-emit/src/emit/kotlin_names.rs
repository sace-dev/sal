//! Kotlin names for the locals of one `SAL-MIR` function. `SAL-MIR` locals are unique per
//! function but may carry `.N` shadowing suffixes or `$` compiler prefixes, so every local gets
//! an injective Kotlin identifier: plain source names stay (keyword-escaped by `kt_ident`),
//! `requires` / `ensures` snapshots become `sal_old_N`, `ensures` results `sal_res` /
//! `sal_res_N`, and every other compiler local `sal_<name>`, each skipping names already taken.

#![forbid(unsafe_code)]

use crate::emit::mir_common::{MirNode, walk_block};
use super::kt_ident;
use sal_mir::mir::{MirFunction, MirPattern, MirStmt};
use std::collections::{BTreeMap, BTreeSet};

/// Kotlin identifiers of one function's locals, plus the locals assigned as a whole.
pub struct Names {
    map: BTreeMap<String, String>,
    taken: BTreeSet<String>,
    assigned: BTreeSet<String>,
}

/// A source-like identifier (letters, digits and `_`, not starting with a digit).
fn is_plain(name: &str) -> bool {
    name.chars().next().is_some_and(|c| c.is_alphabetic() || c == '_') && name.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// `base` or `base.N` (the `SAL-MIR` fresh-name scheme).
fn numbered(name: &str, base: &str) -> bool {
    let suffix = name.strip_prefix(base).map(|rest| rest.strip_prefix('.'));
    match suffix {
        Some(None) => name == base,
        Some(Some(digits)) => !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()),
        None => false,
    }
}

/// `sal_` + `name` with every non-identifier character replaced by `_`.
fn sanitize(name: &str) -> String {
    let body: String = name.chars().map(|c| if c.is_alphanumeric() || c == '_' { c } else { '_' }).collect();
    format!("sal_{}", body.trim_start_matches('_'))
}

/// The first `make(k)` (`k` counting up from `*next`) not in `taken`; `*next` moves past it.
fn pick(taken: &BTreeSet<String>, next: &mut usize, make: impl Fn(usize) -> String) -> String {
    loop {
        let candidate = make(*next);
        *next += 1;
        if !taken.contains(&candidate) {
            return candidate;
        }
    }
}

impl Names {
    /// `true` for an `ensures` result local (`result`, `result.N`).
    // @sace-calls numbered
    pub fn is_result(name: &str) -> bool {
        numbered(name, "result")
    }

    // @sace-calls visit_body
    // @sace-calls is_plain
    // @sace-calls numbered
    // @sace-calls sanitize
    // @sace-calls pick
    pub fn for_fn(f: &MirFunction) -> Self {
        let mut order: Vec<&str> = f.params.iter().map(|p| p.name.as_str()).collect();
        let mut assigned = BTreeSet::new();
        walk_block(&f.body, &mut |node| match node {
            MirNode::Stmt(MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. }) => order.push(name),
            MirNode::Stmt(MirStmt::Assign { place, .. }) if place.fields.is_empty() => {
                assigned.insert(place.local.clone());
            }
            MirNode::Stmt(MirStmt::Match { arms, .. }) => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        order.extend(bindings.iter().map(|b| b.local.as_str()));
                    }
                }
            }
            _ => {}
        });
        let special = |n: &str| numbered(n, "old") || numbered(n, "result");
        let mut taken: BTreeSet<String> = order.iter().filter(|n| is_plain(n) && !special(n)).map(|n| (*n).to_string()).collect();
        let (mut map, mut olds, mut results, mut temps) = (BTreeMap::new(), 0, 0, 0);
        for n in order {
            if map.contains_key(n) {
                continue;
            }
            let kt = if is_plain(n) && !special(n) {
                n.to_string()
            } else if numbered(n, "old") {
                pick(&taken, &mut olds, |k| format!("sal_old_{k}"))
            } else if numbered(n, "result") {
                pick(&taken, &mut results, |k| if k == 0 { "sal_res".to_string() } else { format!("sal_res_{k}") })
            } else {
                let base = sanitize(n);
                pick(&taken, &mut temps, |k| if k == 0 { base.clone() } else { format!("{base}_{k}") })
            };
            taken.insert(kt.clone());
            map.insert(n.to_string(), kt);
        }
        Self { map, taken, assigned }
    }

    /// The Kotlin identifier of the `SAL-MIR` local `name`.
    // @sace-calls kt_ident
    pub fn local(&self, name: &str) -> String {
        kt_ident(self.map.get(name).map_or(name, String::as_str))
    }

    /// `true` if the local `name` is overwritten as a whole (so it is a Kotlin `var`).
    pub fn is_assigned(&self, name: &str) -> bool {
        self.assigned.contains(name)
    }

    /// A fresh `{prefix}{k}` helper identifier (match subjects, narrow loop counters).
    // @sace-calls pick
    pub fn fresh(&mut self, prefix: &str) -> String {
        let mut next = 0;
        let name = pick(&self.taken, &mut next, |k| format!("{prefix}{k}"));
        self.taken.insert(name.clone());
        name
    }
}
