//! Single declarative registry of all 10 SAL compilation targets and their capabilities.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EmitTarget {
    /// Zero-alloc C11 + C header (runs on ARM64, x86-64, RISC-V, ESP32, STM32, Linux, Windows, macOS).
    C,
    /// Zero-lifetime idiomatic Rust (MVS maps to lifetime-free `&T` / `&mut T` / `T`).
    Rust,
    /// Idiomatic Swift 6 host bindings / source (`struct`, `enum`, `inout`, `borrowing`).
    Swift,
    /// Idiomatic Kotlin host bindings / source (`data class`, `sealed interface`).
    Kotlin,
    /// Browser ES2022 JS + TypeScript `.d.ts` style clean output.
    Js,
    /// IEC 61131-3 Structured Text (`ST` / Siemens `SCL`) for industrial PLCs.
    St,
    /// WebGPU Shading Language (WGSL) GPU compute subset (pure, acyclic, 32-bit, zero-alloc).
    Wgsl,
    /// Quint (`.qnt`) model of the pure `FIR` fragment for `quint run` / `quint verify`: a
    /// verification extraction like `sal emit lean`, not a compilation target (no [`TargetSpec`]).
    Quint,
}

impl EmitTarget {
    pub fn parse(s: &str) -> Option<Self> {
        crate::targets::parse_emit_target(s)
    }
}

/// Canonical identifier for every SAL execution or source-emission target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TargetId {
    Jit,
    Aot,
    Wasm,
    C,
    Rust,
    Swift,
    Kotlin,
    Js,
    St,
    Wgsl,
}

/// Target support tier matching SAL's multi-target contract.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetTier {
    /// Full language / Tier 1 core targets (Native, WASM, C11, Rust).
    Tier1,
    /// Managed / platform host bindings (Swift 6, Kotlin/JVM, JS).
    Host,
    /// Verified zero-heap device subsets (WebGPU WGSL, IEC 61131-3 ST).
    Device,
}

impl TargetTier {
    /// The tier of the `core` capability-matrix row.
    #[must_use]
    pub const fn of(core: CoreTarget) -> Self {
        let p = core.profile();
        if p.device {
            Self::Device
        } else if p.host {
            Self::Host
        } else {
            Self::Tier1
        }
    }
}

use sal_core::targets::TargetId as CoreTarget;

impl TargetId {
    /// The `sal_core::targets` capability-matrix row this target compiles under (the JIT and
    /// AOT objects are both `Native`).
    #[must_use]
    pub const fn core(self) -> CoreTarget {
        match self {
            Self::Jit | Self::Aot => CoreTarget::Native,
            Self::Wasm => CoreTarget::Wasm,
            Self::C => CoreTarget::C11,
            Self::Rust => CoreTarget::Rust,
            Self::Swift => CoreTarget::Swift,
            Self::Kotlin => CoreTarget::Kotlin,
            Self::Js => CoreTarget::Js,
            Self::St => CoreTarget::St,
            Self::Wgsl => CoreTarget::Wgsl,
        }
    }
}

/// Static capability flags, read off the `sal_core::targets` capability matrix (the same rows
/// `sal_core::analyze_module_targets` rejects by), never declared separately.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetCapabilities {
    /// `Own<T>`, typed containers and the other heap-runtime types (Native and WASM link it).
    pub supports_heap: bool,
    pub supports_decimal: bool,
    pub supports_f64: bool,
    /// `extern function` declarations.
    pub supports_ffi: bool,
}

impl TargetCapabilities {
    /// The capability flags of the `core` matrix row.
    #[must_use]
    pub const fn of(core: CoreTarget) -> Self {
        let p = core.profile();
        Self { supports_heap: p.heap, supports_decimal: p.decimal, supports_f64: p.scalar64, supports_ffi: p.ffi }
    }
}

/// Declarative metadata for one SAL compilation target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetSpec {
    pub id: TargetId,
    pub name: &'static str,
    pub aliases: &'static [&'static str],
    pub extension: &'static str,
    pub tier: TargetTier,
    pub emit_target: Option<EmitTarget>,
    pub caps: TargetCapabilities,
}

// @sace-calls core
// @sace-calls of
/// A spec whose tier and capabilities come from `id`'s capability-matrix row.
const fn spec(
    id: TargetId,
    name: &'static str,
    aliases: &'static [&'static str],
    extension: &'static str,
    emit_target: Option<EmitTarget>,
) -> TargetSpec {
    let core = id.core();
    TargetSpec { id, name, aliases, extension, tier: TargetTier::of(core), emit_target, caps: TargetCapabilities::of(core) }
}

/// All 10 SAL targets in canonical order.
pub const TARGET_SPECS: &[TargetSpec] = &[
    spec(TargetId::Jit, "jit", &["jit"], "", None),
    spec(TargetId::Aot, "native", &["native", "aot"], "o", None),
    spec(TargetId::Wasm, "wasm", &["wasm", "wasm32"], "wasm", None),
    spec(TargetId::C, "c", &["c", "c11"], "c", Some(EmitTarget::C)),
    spec(TargetId::Rust, "rust", &["rs", "rust"], "rs", Some(EmitTarget::Rust)),
    spec(TargetId::Swift, "swift", &["swift"], "swift", Some(EmitTarget::Swift)),
    spec(TargetId::Kotlin, "kotlin", &["kt", "kotlin"], "kt", Some(EmitTarget::Kotlin)),
    spec(TargetId::Js, "js", &["js", "ts", "javascript"], "mjs", Some(EmitTarget::Js)),
    spec(TargetId::St, "st", &["st", "plc", "iec"], "st", Some(EmitTarget::St)),
    spec(TargetId::Wgsl, "wgsl", &["wgsl"], "wgsl", Some(EmitTarget::Wgsl)),
];

// @sace-calls spec
/// Look up a source-emission target by canonical name or CLI alias.
#[must_use]
pub fn parse_emit_target(raw: &str) -> Option<EmitTarget> {
    let lower = raw.to_ascii_lowercase();
    if matches!(lower.as_str(), "quint" | "qnt") {
        return Some(EmitTarget::Quint);
    }
    TARGET_SPECS
        .iter()
        .find(|spec| spec.emit_target.is_some() && spec.aliases.contains(&lower.as_str()))
        .and_then(|spec| spec.emit_target)
}

// @sace-calls spec
/// Look up target metadata by [`TargetId`].
#[must_use]
pub fn target_spec(id: TargetId) -> Option<&'static TargetSpec> {
    TARGET_SPECS.iter().find(|spec| spec.id == id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn target_specs_are_complete_and_aliases_unique() {
        let mut names = BTreeSet::new();
        let mut aliases = BTreeSet::new();
        for spec in TARGET_SPECS {
            assert!(names.insert(spec.name), "duplicate target `{}`", spec.name);
            assert_eq!(target_spec(spec.id), Some(spec));
            for &alias in spec.aliases {
                assert!(aliases.insert(alias), "duplicate alias `{alias}`");
                if let Some(et) = spec.emit_target {
                    assert_eq!(parse_emit_target(alias), Some(et));
                }
            }
        }
        assert_eq!(TARGET_SPECS.len(), 10);
        assert_eq!(parse_emit_target("Quint"), Some(EmitTarget::Quint));
        assert!(TARGET_SPECS.iter().all(|s| s.emit_target != Some(EmitTarget::Quint)), "Quint has no capability row");
    }

    /// Every spec is its `sal_core::targets` row, every core row has a spec, and source emitters
    /// are exactly the rows the matrix marks `emitted`.
    #[test]
    fn target_specs_match_the_core_capability_matrix() {
        let mut covered = BTreeSet::new();
        for spec in TARGET_SPECS {
            let profile = spec.id.core().profile();
            covered.insert(spec.id.core());
            assert_eq!(spec.caps, TargetCapabilities::of(spec.id.core()), "{}", spec.name);
            assert_eq!((spec.tier == TargetTier::Device, spec.tier == TargetTier::Host), (profile.device, profile.host), "{}", spec.name);
            assert_eq!(spec.emit_target.is_some(), profile.emitted, "{}", spec.name);
            assert_eq!((spec.caps.supports_heap, spec.caps.supports_ffi), (profile.heap, profile.ffi));
        }
        assert_eq!(covered.into_iter().collect::<Vec<_>>(), CoreTarget::ALL);
    }

    #[test]
    fn only_native_and_wasm_objects_link_the_heap_runtime() {
        let with = |f: fn(&TargetCapabilities) -> bool| -> Vec<TargetId> {
            TARGET_SPECS.iter().filter(|s| f(&s.caps)).map(|s| s.id).collect()
        };
        assert_eq!(with(|c| c.supports_heap), [TargetId::Jit, TargetId::Aot, TargetId::Wasm]);
        assert_eq!(with(|c| !c.supports_ffi), [TargetId::Rust, TargetId::St, TargetId::Wgsl]);
        assert_eq!(with(|c| !c.supports_decimal), [TargetId::St, TargetId::Wgsl]);
        assert_eq!(with(|c| !c.supports_f64), [TargetId::Wgsl]);
    }
}
