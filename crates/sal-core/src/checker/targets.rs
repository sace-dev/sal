//! Per-symbol capability tiers and deterministic target-compatibility analysis.
//!
//! Each rule reads a [`crate::targets::TargetProfile`] capability, the single matrix that also
//! drives `sal-mir`'s target specs and mirrors every backend's fail-closed gate. The analysis reads
//! declared types, effects, constructs, builtins, and the call graph without type inference,
//! so a backend remains the final authority on expression-level typing.

mod lowering;
mod scan;
mod structural;
mod types;

use super::SymbolTable;
use crate::ast::{ContractClause, Item, Module};
use crate::contract::ResourceFacts;
use scan::{Key, Node};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

pub use crate::targets::TargetProfile;

/// Minimum runtime profile a symbol and its dependencies need, ordered weakest to strongest.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CapabilityTier {
    /// Scalars of at most 32 bits and no heap: MCU, GPU, PLC.
    #[default]
    Core32,
    /// Adds 64-bit scalars and `Decimal`: CPU, WASM, JVM.
    Core64,
    /// Adds heap values or hosted effects (`alloc`, `io`, `net`, `log`): hosted applications.
    Alloc,
}

/// A compilation target in canonical report order. `Native` covers Cranelift JIT and AOT.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TargetId {
    Native,
    Wasm,
    C11,
    Rust,
    Swift,
    Kotlin,
    Js,
    Wgsl,
    St,
}

impl TargetId {
    pub const ALL: [Self; 9] = [
        Self::Native, Self::Wasm, Self::C11, Self::Rust, Self::Swift, Self::Kotlin, Self::Js,
        Self::Wgsl, Self::St,
    ];

    #[must_use]
    pub const fn label(self) -> &'static str {
        self.profile().label
    }

    // @sace-calls profile_of
    /// This target's row of the [`crate::targets`] capability matrix.
    #[must_use]
    pub const fn profile(self) -> &'static TargetProfile {
        crate::targets::profile_of(self)
    }
    /// Canonical lowercase keyword used in `target(<name>)` overrides.
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Native => "native",
            Self::Wasm => "wasm",
            Self::C11 => "c",
            Self::Rust => "rust",
            Self::Swift => "swift",
            Self::Kotlin => "kotlin",
            Self::Js => "js",
            Self::Wgsl => "wgsl",
            Self::St => "st",
        }
    }
    /// Parses a `target(<name>)` override keyword (canonical lowercase names plus `c11`).
    #[must_use]
    pub fn parse_keyword(name: &str) -> Option<Self> {
        match name {
            "native" => Some(Self::Native),
            "wasm" => Some(Self::Wasm),
            "c" | "c11" => Some(Self::C11),
            "rust" => Some(Self::Rust),
            "swift" => Some(Self::Swift),
            "kotlin" => Some(Self::Kotlin),
            "js" => Some(Self::Js),
            "wgsl" => Some(Self::Wgsl),
            "st" => Some(Self::St),
            _ => None,
        }
    }
}

/// Deterministic reason code explaining why a target cannot compile a symbol.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TargetIncompatibilityReason {
    UsesEffect(String),
    UsesHeapType(String),
    UsesGenericType(String),
    UsesDecimal,
    Uses64BitScalar(String),
    Uses128BitScalar(String),
    UsesNarrowScalar(String),
    UsesChoiceOrMatch,
    UsesPayloadChoice,
    UsesScalarEdit,
    UsesFixedArray,
    UsesRecursion,
    UsesExternFn,
    UsesInterface,
    UsesBuiltin(String),
    /// An item this target does not lower as an export, such as a `test` item, which only
    /// `sal test` runs (on the Native JIT).
    PendingLowering(String),
    /// A referenced type is not declared in the module.
    UnknownType(String),
    /// A called function is incompatible, or the callee is not declared in the module.
    TransitiveCallee(String),
}

impl fmt::Display for TargetIncompatibilityReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (code, detail) = match self {
            Self::UsesEffect(d) => ("UsesEffect", Some(d)),
            Self::UsesHeapType(d) => ("UsesHeapType", Some(d)),
            Self::UsesGenericType(d) => ("UsesGenericType", Some(d)),
            Self::UsesDecimal => ("UsesDecimal", None),
            Self::Uses128BitScalar(d) => ("Uses128BitScalar", Some(d)),
            Self::Uses64BitScalar(d) => ("Uses64BitScalar", Some(d)),
            Self::UsesNarrowScalar(d) => ("UsesNarrowScalar", Some(d)),
            Self::UsesChoiceOrMatch => ("UsesChoiceOrMatch", None),
            Self::UsesPayloadChoice => ("UsesPayloadChoice", None),
            Self::UsesScalarEdit => ("UsesScalarEdit", None),
            Self::UsesFixedArray => ("UsesFixedArray", None),
            Self::UsesRecursion => ("UsesRecursion", None),
            Self::UsesExternFn => ("UsesExternFn", None),
            Self::UsesInterface => ("UsesInterface", None),
            Self::UsesBuiltin(d) => ("UsesBuiltin", Some(d)),
            Self::PendingLowering(d) => ("PendingLowering", Some(d)),
            Self::UnknownType(d) => ("UnknownType", Some(d)),
            Self::TransitiveCallee(d) => ("TransitiveCallee", Some(d)),
        };
        match detail {
            Some(detail) => write!(f, "{code}({detail})"),
            None => f.write_str(code),
        }
    }
}

/// Whether one target can compile a symbol, with sorted reasons when it cannot.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TargetCompat {
    Compatible,
    Incompatible(Vec<TargetIncompatibilityReason>),
}

impl TargetCompat {
    #[must_use]
    pub fn reasons(&self) -> &[TargetIncompatibilityReason] {
        match self {
            Self::Compatible => &[],
            Self::Incompatible(reasons) => reasons,
        }
    }
}

/// Resource facts and per-target verdicts for one symbol.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolTargetReport {
    pub facts: ResourceFacts,
    pub targets: BTreeMap<TargetId, TargetCompat>,
    /// Per-target resource facts when overridden by `target(...)` bodies.
    pub target_facts: BTreeMap<TargetId, ResourceFacts>,
}

impl SymbolTargetReport {
    #[must_use]
    pub fn is_compatible(&self, target: TargetId) -> bool {
        self.facts.compatible_targets.contains(&target)
    }

    #[must_use]
    pub fn reasons(&self, target: TargetId) -> &[TargetIncompatibilityReason] {
        self.targets.get(&target).map_or(&[], TargetCompat::reasons)
    }
}

/// One line such as `Native ✓ / WASM ✓ / ... / PLC ✗ (UsesDecimal)`.
impl fmt::Display for SymbolTargetReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (idx, (target, compat)) in self.targets.iter().enumerate() {
            if idx > 0 {
                f.write_str(" / ")?;
            }
            match compat.reasons() {
                [] => write!(f, "{} ✓", target.label())?,
                reasons => {
                    let joined =
                        reasons.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
                    write!(f, "{} ✗ ({joined})", target.label())?;
                }
            }
        }
        Ok(())
    }
}

/// Per-symbol reports for a module, split by SAL namespace.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ModuleTargetReport {
    /// Units, records, choices, and interfaces by name.
    pub types: BTreeMap<String, SymbolTargetReport>,
    /// Functions and extern functions by name.
    pub functions: BTreeMap<String, SymbolTargetReport>,
    /// Test items by name; a `test "foo"` never shares a key with `function foo`.
    pub tests: BTreeMap<String, SymbolTargetReport>,
}

impl ModuleTargetReport {
    #[must_use]
    pub fn for_item(&self, item: &Item) -> Option<&SymbolTargetReport> {
        let name = item.qualified_name();
        match item.namespace() {
            "type" => self.types.get(&name),
            "test" => self.tests.get(&name),
            _ => self.functions.get(&name),
        }
    }
}

/// Whether following call edges from `start` leads back to `start`.
fn calls_back(nodes: &BTreeMap<Key, Node>, start: &str) -> bool {
    let mut seen = BTreeSet::new();
    let mut stack = vec![start.to_string()];
    while let Some(name) = stack.pop() {
        let Some(node) = nodes.get(&("value", name)) else {
            continue;
        };
        for callee in &node.calls {
            if callee == start {
                return true;
            }
            if seen.insert(callee) {
                stack.push(callee.clone());
            }
        }
    }
    false
}

// @sace-calls reject_unless
/// Mark direct and mutual recursion in the module call graph.
fn mark_call_graph(nodes: &mut BTreeMap<Key, Node>) {
    let recursive: Vec<Key> = nodes
        .keys()
        .filter(|(namespace, name)| *namespace == "value" && calls_back(nodes, name))
        .cloned()
        .collect();
    for key in recursive {
        if let Some(node) = nodes.get_mut(&key) {
            node.facts.is_recursive = true;
            node.reject_unless(|p| p.recursion, &TargetIncompatibilityReason::UsesRecursion);
        }
    }
}

// @sace-calls reject
// @sace-calls absorb
/// Monotone worklist fixpoint over reverse dependency edges; fails closed on undeclared symbols.
fn propagate(nodes: &mut BTreeMap<Key, Node>) {
    let mut users: BTreeMap<Key, BTreeSet<Key>> = BTreeMap::new();
    for (key, node) in nodes.iter() {
        let types = node.types.iter().map(|name| ("type", name.clone()));
        let calls = node.calls.iter().map(|name| ("value", name.clone()));
        for dep in types.chain(calls).filter(|dep| dep != key) {
            users.entry(dep).or_default().insert(key.clone());
        }
    }
    let mut queue: BTreeSet<Key> = users.keys().cloned().collect();
    while let Some(key) = queue.pop_first() {
        let Some(dep) = nodes.get(&key).cloned() else {
            let reason = if key.0 == "type" {
                TargetIncompatibilityReason::UnknownType(key.1.clone())
            } else {
                TargetIncompatibilityReason::TransitiveCallee(key.1.clone())
            };
            for user in users.get(&key).into_iter().flatten() {
                if let Some(node) = nodes.get_mut(user) {
                    node.reject(&TargetId::ALL, &reason);
                    queue.insert(user.clone());
                }
            }
            continue;
        };
        for user in users.get(&key).into_iter().flatten() {
            if nodes.get_mut(user).is_some_and(|node| node.absorb(&key, &dep)) {
                queue.insert(user.clone());
            }
        }
    }
}

// @sace-calls finish
// @sace-calls scan_symbol
/// Compute every symbol's capability tier and per-target verdict, including transitive ones.
#[must_use]
// @sace-calls resolve_module
// @sace-calls resolve_module_for_target
pub fn analyze_module_targets(module: &Module) -> ModuleTargetReport {
    let run_pass = |m: &Module| -> ModuleTargetReport {
        // Duplicate declarations yield an empty table, so every user call fails closed.
        let table = SymbolTable::from_items(&m.items).unwrap_or_default();
        let mut nodes: BTreeMap<Key, Node> = m
            .items
            .iter()
            .map(|item| ((item.namespace(), item.name().to_string()), scan_symbol(item, &table)))
            .collect();
        mark_call_graph(&mut nodes);
        propagate(&mut nodes);
        let mut report = ModuleTargetReport::default();
        for ((namespace, name), node) in nodes {
            let map = match namespace {
                "type" => &mut report.types,
                "test" => &mut report.tests,
                _ => &mut report.functions,
            };
            map.insert(name, node.finish());
        }
        report
    };
    let merge = |base: &mut BTreeMap<String, SymbolTargetReport>,
                 per: &BTreeMap<String, SymbolTargetReport>,
                 target: TargetId| {
        for (name, sym) in base {
            let Some(per_sym) = per.get(name) else { continue };
            if let Some(compat) = per_sym.targets.get(&target) {
                sym.targets.insert(target, compat.clone());
                sym.facts.compatible_targets = sym
                    .targets
                    .iter()
                    .filter(|(_, c)| **c == TargetCompat::Compatible)
                    .map(|(t, _)| *t)
                    .collect();
            }
            let mut per_facts = per_sym.facts.clone();
            per_facts.compatible_targets.clone_from(&sym.facts.compatible_targets);
            sym.target_facts.insert(target, per_facts);
        }
    };
    // Symbols are keyed and linked by their qualified (`a::b::name`) names.
    let resolved = super::resolve_module(module);
    let mut report = run_pass(&resolved);
    let overridden: BTreeSet<TargetId> = resolved
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Fn(f) if !f.target_overrides.is_empty() => Some(&f.target_overrides),
            _ => None,
        })
        .flatten()
        .map(|ov| ov.target)
        .collect();
    for target in overridden {
        let per = run_pass(&super::target_overrides::resolve_module_for_target(&resolved, target));
        merge(&mut report.types, &per.types, target);
        merge(&mut report.functions, &per.functions, target);
        merge(&mut report.tests, &per.tests, target);
    }
    report
}

// @sace-calls reject
// @sace-calls reject_unless
// @sace-calls check_stack_secrets
// @sace-calls use_type
// @sace-calls use_sig
// @sace-calls use_choice
// @sace-calls use_stmts
// @sace-calls use_expr
// @sace-calls use_builtin
// @sace-calls as_fn
fn scan_symbol(item: &Item, table: &SymbolTable) -> Node {
    let mut node = Node::default();
    match item {
        Item::Unit(u) => node.use_type(&u.base),
        Item::TypeAlias(t) => {
            node.use_type(&t.base);
            if let Some(pred) = &t.predicate {
                node.use_expr(pred, table);
            }
        }
        Item::Record(r) => {
            for field in &r.fields {
                node.use_type(&field.ty);
            }
        }
        Item::Choice(c) => node.use_choice(c),
        Item::Interface(i) => {
            node.reject_unless(|p| p.interfaces, &TargetIncompatibilityReason::UsesInterface);
            for method in &i.methods {
                node.use_sig(method, table);
            }
        }
        Item::Fn(f) => {
            node.namespace = f.sig.namespace.clone();
            // Generic functions and records lower everywhere through monomorphization.
            node.use_sig(&f.sig, table);
            for clause in &f.contracts {
                let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) | ContractClause::Decreases(e, _)) = clause;
                node.use_expr(e, table);
            }
            node.use_stmts(&f.body, table);
            // @sace-calls implied_builtins
            structural::implied_builtins(f, table).into_iter().for_each(|b| node.use_builtin(b));
        }
        // Laws are specifications: no target ever compiles them.
        Item::Law(_) | Item::Use(_) => {}
        Item::Test(t) => {
            // `sal test` runs test items on the Native JIT; no other target exports them.
            let reason = TargetIncompatibilityReason::PendingLowering("test items".to_string());
            let exported: Vec<TargetId> =
                TargetId::ALL.into_iter().filter(|t| *t != TargetId::Native).collect();
            node.reject(&exported, &reason);
            let decl = t.as_fn();
            node.namespace = decl.sig.namespace.clone();
            node.use_sig(&decl.sig, table);
            node.use_stmts(&t.body, table);
            // @sace-calls implied_builtins
            structural::implied_builtins(&decl, table).into_iter().for_each(|b| node.use_builtin(b));
        }
        Item::ExternFn(sig) => {
            node.facts.uses_ffi = true;
            node.reject_unless(|p| p.ffi, &TargetIncompatibilityReason::UsesExternFn);
            node.use_sig(sig, table);
        }
        Item::Global(g) => {
            node.use_type(&g.ty);
            node.use_expr(&g.value, table);
        }
    }
    node.check_stack_secrets(table);
    node
}
