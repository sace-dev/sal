//! The single SAL target capability matrix: one declarative [`TargetProfile`] per compilation
//! target. `checker::targets` derives every per-symbol rejection from it, `sal-mir`'s
//! `TARGET_SPECS` derive their capability flags from it, and the `sal-emit` parity tests check
//! each source emitter's `SAL-MIR` gate against it, so the three can never disagree.

/// The single compilation-target identifier, declared next to the per-symbol reports.
pub use crate::checker::targets::TargetId;

/// [`TargetId::profile`]: the capability-matrix row of `id`.
#[must_use]
pub const fn profile_of(id: TargetId) -> &'static TargetProfile {
    match id {
        TargetId::Native => &NATIVE,
        TargetId::Wasm => &WASM,
        TargetId::C11 => &C11,
        TargetId::Rust => &RUST,
        TargetId::Swift => &SWIFT,
        TargetId::Kotlin => &KOTLIN,
        TargetId::Js => &JS,
        TargetId::Wgsl => &WGSL,
        TargetId::Glsl => &GLSL,
        TargetId::St => &ST,
    }
}

/// How far a target lowers `Secret<T>` and `secret(...)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SecretSupport {
    /// Host code cannot enforce information flow: every `Secret<T>` fails closed.
    None,
    /// Stack values only, scrubbed at each `Drop` (C11 links no heap runtime that could scrub
    /// `Secret<String>` / `Secret<Bytes>` buffers or `Own` boxes).
    StackOnly,
    /// Every `Secret<T>`: Native scrubs through its heap runtime, and WASM zeroes stack slots at
    /// each `Drop` plus the heap buffers of `Secret<Own<T>>`, `Secret<String>` and `Secret<Bytes>`
    /// when they are freed (a `Secret` inside a container's runtime storage is rejected).
    Full,
}

/// Which `edit` parameter types a target passes by reference. Records and fixed arrays
/// (`edit Array<T, N>`, `edit GenericRec<T>`) are references on every target.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct EditSupport {
    /// `edit` scalars (Kotlin and JS cannot update a primitive through a reference).
    pub scalar: bool,
    /// `edit` choices, including the `Option` / `Result` payload choices.
    pub choice: bool,
    /// `edit Slice<T>` views.
    pub slice: bool,
}

/// Which runtime builtins (`sal_core::builtins`) a target lowers without the SAL heap runtime.
#[allow(clippy::struct_excessive_bools)] // Independent capability flags, not a state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct BuiltinSupport {
    /// Every `decimal*` builtin.
    pub decimal: bool,
    /// `stringLength`, `stringEquals` and `stringByteAt` (UTF-8 text views).
    pub string_view: bool,
    /// `stringConcat`.
    pub string_concat: bool,
    /// Every runtime builtin, `bytes*` and the containers included (the heap runtime).
    pub all: bool,
}

/// One row of the capability matrix. Every `false` / weaker entry is a fail-closed rejection
/// in that target's backend.
#[allow(clippy::struct_excessive_bools)] // Independent capability flags, not a state machine.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetProfile {
    pub id: TargetId,
    /// Report label (`Native ✓ / WASM ✓ / ...`).
    pub label: &'static str,
    /// A managed / platform host binding (Swift 6, Kotlin/JVM, JS) rather than a Tier 1 core
    /// target (`sal_mir::targets::TargetTier::Host`).
    pub host: bool,
    /// A verified zero-heap device subset (WebGPU WGSL, IEC 61131-3 ST).
    pub device: bool,
    /// A source emitter (`sal emit`), as opposed to a native or WASM object backend.
    pub emitted: bool,
    /// `Own<T>`, typed containers, `StrSlice` and every heap-runtime builtin.
    pub heap: bool,
    /// `Own<T>` boxes (`own` / `unbox`, deep clones and drops): Native and the WASM linear-memory heap.
    pub own: bool,
    pub int8_16: bool,
    pub scalar64: bool,
    pub int128: bool,
    pub decimal: bool,
    pub string: bool,
    pub bytes: bool,
    /// Payload choices, `Option` / `Result`, `try`, and first-class function values.
    pub payload_choice: bool,
    pub match_: bool,
    pub recursion: bool,
    /// `alloc`, `io`, `net`, `log` and `ffi` effects.
    pub hosted_effects: bool,
    /// Any declared effect at all (WGSL compute kernels are pure).
    pub effects: bool,
    /// `extern function` declarations (FFI).
    pub ffi: bool,
    /// `Slice<T>` views over scalars and their builtins.
    pub slice: bool,
    /// Structural `hash` (folds 64-bit wrapping words).
    pub hash: bool,
    /// `Slice<T>` views over records, choices, arrays and other non-view-scalar elements.
    pub slice_agg: bool,
    /// Functions returning a fixed `Array<T, N>` by value.
    pub array_return: bool,
    /// Zero-length `Array<T, 0>`.
    pub zero_array: bool,
    /// `gpuSample*` texture reads (`crate::builtins::float_math`): GPU shader targets only.
    pub gpu_texture: bool,
    pub secret: SecretSupport,
    pub edit: EditSupport,
    pub builtins: BuiltinSupport,
}

const EDIT_ALL: EditSupport = EditSupport { scalar: true, choice: true, slice: true };
const NO_BUILTINS: BuiltinSupport = BuiltinSupport { decimal: false, string_view: false, string_concat: false, all: false };
const DEC_TEXT: BuiltinSupport = BuiltinSupport { decimal: true, string_view: true, string_concat: false, all: false };

/// Native (Cranelift JIT / AOT): the full language and the heap runtime.
const NATIVE: TargetProfile = TargetProfile {
    id: TargetId::Native, label: "Native", host: false, device: false, emitted: false, heap: true, own: true,
    int8_16: true, scalar64: true, int128: true, decimal: true, string: true, bytes: true,
    payload_choice: true, match_: true, recursion: true, hosted_effects: true, effects: true,
    ffi: true, slice: true, hash: true, slice_agg: true, array_return: true, zero_array: true, gpu_texture: false,
    secret: SecretSupport::Full, edit: EDIT_ALL,
    builtins: BuiltinSupport { decimal: true, string_view: true, string_concat: true, all: true },
};

/// WebAssembly 1.0: aggregates and 128-bit integers in linear memory, plus the lazily emitted
/// linear-memory heap (`String`, `StrSlice`, `Bytes`, `Own`, every typed container and the
/// `SAL-7` multi-word families), so it matches Native row for row.
const WASM: TargetProfile = TargetProfile { id: TargetId::Wasm, label: "WASM", ..NATIVE };

const C11: TargetProfile = TargetProfile {
    id: TargetId::C11, label: "C11", emitted: true, heap: false, own: false, bytes: false,
    slice_agg: false, array_return: false, secret: SecretSupport::StackOnly, builtins: DEC_TEXT,
    ..NATIVE
};

const RUST: TargetProfile = TargetProfile {
    id: TargetId::Rust, label: "Rust", emitted: true, heap: false, own: false, ffi: false,
    secret: SecretSupport::None, builtins: DEC_TEXT, ..NATIVE
};

const SWIFT: TargetProfile = TargetProfile {
    id: TargetId::Swift, label: "Swift", host: true, emitted: true, heap: false, own: false,
    int128: false, secret: SecretSupport::None,
    builtins: BuiltinSupport { string_concat: true, ..DEC_TEXT }, ..NATIVE
};

/// Kotlin passes only records and arrays by reference.
const KOTLIN: TargetProfile = TargetProfile {
    id: TargetId::Kotlin, label: "Kotlin", edit: EditSupport { scalar: false, choice: false, slice: false }, ..SWIFT
};

/// JS passes records, choices, arrays and `Slice<T>` views (never a `BigInt`) by reference.
const JS: TargetProfile = TargetProfile {
    id: TargetId::Js, label: "JS", bytes: false, edit: EditSupport { scalar: false, ..EDIT_ALL },
    builtins: DEC_TEXT, ..SWIFT
};

/// WebGPU compute subset: pure, acyclic, 32-bit, zero-alloc, no `match`.
const WGSL: TargetProfile = TargetProfile {
    id: TargetId::Wgsl, label: "WGSL", int8_16: false, scalar64: false, match_: false,
    effects: false, zero_array: false, gpu_texture: true, ..ST
};

/// OpenGL / Vulkan GLSL compute & shader subset (matches WGSL capability profile).
const GLSL: TargetProfile = TargetProfile { id: TargetId::Glsl, label: "GLSL", ..WGSL };

/// The canonical matrix in [`TargetId::ALL`] order.
pub const PROFILES: [TargetProfile; 9] = [NATIVE, WASM, C11, RUST, SWIFT, KOTLIN, JS, WGSL, ST];

/// IEC 61131-3 Structured Text, the zero-heap device row WGSL narrows further.
const ST: TargetProfile = TargetProfile {
    id: TargetId::St, label: "PLC", host: false, device: true, emitted: true, heap: false, own: false,
    int8_16: true, scalar64: true, int128: false, decimal: false, string: false, bytes: false,
    payload_choice: false, match_: true, recursion: false, hosted_effects: false, effects: true,
    ffi: false, slice: false, hash: false, slice_agg: false, array_return: true,
    zero_array: true, gpu_texture: false, secret: SecretSupport::None, edit: EDIT_ALL, builtins: NO_BUILTINS,
};

/// Every target whose profile fails `supported`, in canonical order.
#[must_use]
pub fn targets_without(supported: impl Fn(&TargetProfile) -> bool) -> Vec<TargetId> {
    PROFILES.iter().filter(|p| !supported(p)).map(|p| p.id).collect()
}

/// Whether `target` lowers the runtime builtin `name` (a [`crate::builtins::BUILTIN_SPECS`] entry).
#[must_use]
pub fn lowers_builtin(target: TargetId, name: &str) -> bool {
    let b = target.profile().builtins;
    b.all
        || (b.decimal && name.starts_with("decimal"))
        || (b.string_view && matches!(name, "stringLength" | "stringEquals" | "stringByteAt"))
        || (b.string_concat && name == "stringConcat")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn profiles_are_indexed_by_target_id_with_unique_labels() {
        let mut labels = std::collections::BTreeSet::new();
        for (index, id) in TargetId::ALL.into_iter().enumerate() {
            assert_eq!(PROFILES[index].id, id);
            assert_eq!(id.profile().id, id);
            assert!(labels.insert(id.label()), "duplicate label {}", id.label());
        }
    }

    #[test]
    fn only_native_and_wasm_link_the_heap_runtime() {
        let objects = [TargetId::Native, TargetId::Wasm];
        assert_eq!(targets_without(|p| !p.heap), objects);
        assert_eq!(targets_without(|p| !p.own), objects);
        assert_eq!(targets_without(|p| !p.bytes), [TargetId::Native, TargetId::Wasm, TargetId::Rust, TargetId::Swift, TargetId::Kotlin]);
        assert_eq!(targets_without(|p| !p.builtins.all), objects);
        let wasm = TargetProfile { id: TargetId::Native, label: "Native", ..WASM };
        assert_eq!(wasm, NATIVE, "WASM differs from Native only in its id and label");
        let emitted = targets_without(|p| !p.emitted);
        assert_eq!(emitted, &TargetId::ALL[2..]);
        assert_eq!(targets_without(|p| !p.device), [TargetId::Wgsl, TargetId::St]);
        assert_eq!(targets_without(|p| !p.host), [TargetId::Swift, TargetId::Kotlin, TargetId::Js]);
        assert_eq!(targets_without(|p| !p.gpu_texture), [TargetId::Wgsl]);
    }

    #[test]
    fn matrix_resolves_the_audited_contradictions() {
        use TargetId::{C11, Js, Kotlin, Native, Rust, St, Swift, Wasm, Wgsl};
        assert!(Wasm.profile().int128 && Wasm.profile().slice_agg);
        assert!(Wasm.profile().string && lowers_builtin(Wasm, "stringConcat") && Wasm.profile().bytes);
        assert_eq!(C11.profile().secret, SecretSupport::StackOnly);
        for name in ["stringLength", "stringEquals", "stringByteAt", "decimalAdd"] {
            assert!(lowers_builtin(C11, name) && lowers_builtin(Js, name), "{name}");
        }
        assert!(Js.profile().ffi && Js.profile().edit.slice && Js.profile().edit.choice);
        assert!(!Kotlin.profile().edit.choice && !Kotlin.profile().edit.scalar);
        for name in ["bytesLength", "bytesGet"] {
            assert_eq!(TargetId::ALL.into_iter().filter(|t| lowers_builtin(*t, name)).collect::<Vec<_>>(), [Native, Wasm]);
        }
        assert!(lowers_builtin(Swift, "stringConcat") && !lowers_builtin(Rust, "stringConcat"));
        assert_eq!(targets_without(|p| p.ffi), [Rust, Wgsl, St]);
        assert_eq!(targets_without(|p| p.int128), [Swift, Kotlin, Js, Wgsl, St]);
    }
}
