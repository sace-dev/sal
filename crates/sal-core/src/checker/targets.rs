//! Per-symbol capability tiers and deterministic target-compatibility analysis.
//!
//! Each rule mirrors a fail-closed rejection in a `sal-codegen` backend. The analysis reads
//! declared types, effects, constructs, builtins, and the call graph without type inference,
//! so a backend remains the final authority on expression-level typing.

mod lowering;
mod scan;
mod structural;

use super::SymbolTable;
use crate::ast::{ContractClause, Item, Module};
use crate::contract::ResourceFacts;
use scan::{Key, Node};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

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
        match self {
            Self::Native => "Native",
            Self::Wasm => "WASM",
            Self::C11 => "C11",
            Self::Rust => "Rust",
            Self::Swift => "Swift",
            Self::Kotlin => "Kotlin",
            Self::Js => "JS",
            Self::Wgsl => "WGSL",
            Self::St => "PLC",
        }
    }
}

/// Source emitters, none of which lower interfaces, heap-runtime types, `Secret<T>` or `Id<T>`.
const EMITTED: &[TargetId] = &[
    TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js, TargetId::Wgsl,
    TargetId::St,
];

/// Zero-heap device subsets.
const DEVICE: &[TargetId] = &[TargetId::Wgsl, TargetId::St];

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

// @sace-calls reject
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
            node.reject(DEVICE, &TargetIncompatibilityReason::UsesRecursion);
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
pub fn analyze_module_targets(module: &Module) -> ModuleTargetReport {
    // Symbols are keyed and linked by their qualified (`a::b::name`) names.
    let module = &super::resolve_module(module);
    // Duplicate declarations yield an empty table, so every user call fails closed.
    let table = SymbolTable::from_items(&module.items).unwrap_or_default();
    let mut nodes: BTreeMap<Key, Node> = module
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
}

// @sace-calls reject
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
        Item::Record(r) => {
            for field in &r.fields {
                node.use_type(&field.ty);
            }
        }
        Item::Choice(c) => node.use_choice(c),
        Item::Interface(i) => {
            node.reject(EMITTED, &TargetIncompatibilityReason::UsesInterface);
            for method in &i.methods {
                node.use_sig(method, table);
            }
        }
        Item::Fn(f) => {
            // Generic functions and records lower everywhere through monomorphization.
            node.use_sig(&f.sig, table);
            for clause in &f.contracts {
                let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _)) = clause;
                node.use_expr(e, table);
            }
            node.use_stmts(&f.body, table);
            // @sace-calls implied_builtins
            structural::implied_builtins(f, table).into_iter().for_each(|b| node.use_builtin(b));
        }
        // Laws are specifications: no target ever compiles them.
        Item::Law(_) => {}
        Item::Test(t) => {
            // `sal test` runs test items on the Native JIT; no other target exports them.
            let reason = TargetIncompatibilityReason::PendingLowering("test items".to_string());
            let exported: Vec<TargetId> =
                TargetId::ALL.into_iter().filter(|t| *t != TargetId::Native).collect();
            node.reject(&exported, &reason);
            let decl = t.as_fn();
            node.use_sig(&decl.sig, table);
            node.use_stmts(&t.body, table);
            // @sace-calls implied_builtins
            structural::implied_builtins(&decl, table).into_iter().for_each(|b| node.use_builtin(b));
        }
        Item::ExternFn(sig) => {
            use TargetId::{Js, Rust, St, Wgsl};
            node.facts.uses_ffi = true;
            node.reject(&[Rust, Js, Wgsl, St], &TargetIncompatibilityReason::UsesExternFn);
            node.use_sig(sig, table);
        }
    }
    node
}
