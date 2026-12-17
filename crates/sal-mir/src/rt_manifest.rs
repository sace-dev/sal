//! `RT_MANIFEST`: the single declarative source of truth for every exported `sal_rt_*` C-ABI
//! runtime symbol (name, C signature, runtime group, and the trap a failing call reports). The
//! native runtime registers exactly these symbols, and the LLVM and Cranelift backends declare
//! every runtime import with the signature recorded here and check a direct `extern` call of
//! every trapping symbol, so no backend keeps its own arity, signature or trapping table.

/// The runtime area a `sal_rt_*` symbol belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RtGroup {
    /// Strings, printing, hashing, allocation counting, and the sticky error / trap flags.
    Core,
    /// Single-word `List` and `Map` handles.
    Collections,
    /// Single-word ordered `Set` and FIFO `Queue` handles.
    Ordered,
    /// Single-word generational `Pool` arenas.
    Pool,
    /// Heap boxes of `Own<T>`.
    Own,
    /// `Decimal128` handles and their frame-scoped release.
    Decimal,
    /// Mutable `Bytes` buffers.
    Bytes,
    /// In-place updates and drops of uniquely owned containers (direct ownership).
    DirectOwn,
    /// Containers of multi-word elements (`*_words`).
    MultiWord,
    /// Scrub marks of `Secret<T>` buffers and boxes.
    Secret,
    /// Views handed to foreign `extern` functions.
    Ffi,
}

use crate::trap::TrapCode;

/// A C-ABI parameter or return type of a runtime symbol.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RtTy {
    /// A 64-bit integer word (handles, indices, values, flags).
    I64,
    /// A raw data pointer (`*const u8`, `*const i64`, `*mut i64`).
    Ptr,
    /// An IEEE-754 double.
    F64,
    /// No value (return type only).
    Void,
}

/// The C signature and group of one exported `sal_rt_*` symbol.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RtSymbolSpec {
    pub name: &'static str,
    pub params: &'static [RtTy],
    pub ret: RtTy,
    pub group: RtGroup,
    /// The [`TrapCode`] a failing call records in the sticky runtime error flag, when the symbol
    /// can fail: a direct `extern` call of it is then checked like the builtin. `None`: never
    /// checked as a plain `extern` (a builtin call is still checked when its MIR asks).
    pub trap: Option<TrapCode>,
}

const I: RtTy = RtTy::I64;
const P: RtTy = RtTy::Ptr;

/// An `i64`-returning entry (`RtSymbolSpec { ret, ..rt(..) }` sets another return type);
/// [`flatten`] sets its group from the table that lists it.
const fn rt(name: &'static str, params: &'static [RtTy]) -> RtSymbolSpec {
    RtSymbolSpec { name, params, ret: RtTy::I64, group: RtGroup::Core, trap: None }
}

// @sace-calls rt
/// [`rt`] for a symbol whose failure reports `trap`.
const fn tr(trap: TrapCode, name: &'static str, params: &'static [RtTy]) -> RtSymbolSpec {
    RtSymbolSpec { trap: Some(trap), ..rt(name, params) }
}

const B: TrapCode = TrapCode::Bounds;
const C: TrapCode = TrapCode::Cast;
const O: TrapCode = TrapCode::Overflow;

const CORE: &[RtSymbolSpec] = &[
    rt("sal_rt_str_from_utf8", &[P, I]), rt("sal_rt_str_len", &[I]),
    tr(B, "sal_rt_str_byte_at", &[I, I]), tr(B, "sal_rt_str_slice", &[I, I, I]),
    rt("sal_rt_str_concat", &[I, I]), rt("sal_rt_str_eq", &[I, I]),
    rt("sal_rt_hash_init", &[]), rt("sal_rt_hash_mix", &[I, I]),
    rt("sal_rt_live_allocations", &[]), rt("sal_rt_io_print_i64", &[I]),
    rt("sal_rt_io_print_str", &[I]), rt("sal_rt_has_arith_error", &[]),
    rt("sal_rt_set_arith_error", &[]), rt("sal_rt_set_trap", &[I]),
    rt("sal_rt_take_arith_error", &[]), rt("sal_rt_handle_release", &[I, I]),
    rt("sal_rt_live_strings", &[]), rt("sal_rt_str_clone", &[I]),
];

const COLLECTIONS: &[RtSymbolSpec] = &[
    rt("sal_rt_list_new", &[]), rt("sal_rt_list_clone", &[I]),
    rt("sal_rt_list_drop", &[I]), rt("sal_rt_list_rc", &[I]),
    rt("sal_rt_list_push", &[I, I]), rt("sal_rt_list_len", &[I]),
    tr(B, "sal_rt_list_get", &[I, I]), rt("sal_rt_list_set", &[I, I, I]),
    rt("sal_rt_map_new", &[]), rt("sal_rt_map_clone", &[I]),
    rt("sal_rt_map_drop", &[I]), rt("sal_rt_map_rc", &[I]),
    rt("sal_rt_map_set", &[I, I, I]), tr(O, "sal_rt_map_get", &[I, I]),
    rt("sal_rt_map_has", &[I, I]), rt("sal_rt_map_len", &[I]),
    rt("sal_rt_map_remove", &[I, I]), tr(B, "sal_rt_map_key_at", &[I, I]),
    tr(B, "sal_rt_map_val_at", &[I, I]),
];

const ORDERED: &[RtSymbolSpec] = &[
    rt("sal_rt_set_new", &[]), rt("sal_rt_set_clone", &[I]),
    rt("sal_rt_set_drop", &[I]), rt("sal_rt_set_rc", &[I]),
    rt("sal_rt_set_insert", &[I, I]), rt("sal_rt_set_contains", &[I, I]),
    rt("sal_rt_set_remove", &[I, I]), rt("sal_rt_set_len", &[I]),
    tr(B, "sal_rt_set_get_at", &[I, I]), rt("sal_rt_queue_new", &[]),
    rt("sal_rt_queue_clone", &[I]), rt("sal_rt_queue_drop", &[I]),
    rt("sal_rt_queue_rc", &[I]), rt("sal_rt_queue_push", &[I, I]),
    tr(O, "sal_rt_queue_pop", &[I]), tr(O, "sal_rt_queue_peek", &[I]),
    rt("sal_rt_queue_len", &[I]),
];

const POOL: &[RtSymbolSpec] = &[
    rt("sal_rt_pool_new", &[]), tr(B, "sal_rt_pool_new_bounded", &[I]),
    rt("sal_rt_pool_drop", &[I]), rt("sal_rt_pool_alloc", &[I, I]),
    tr(O, "sal_rt_pool_get", &[I, I]), rt("sal_rt_pool_set", &[I, I, I]),
    rt("sal_rt_pool_free", &[I, I]), rt("sal_rt_pool_is_live", &[I, I]),
    rt("sal_rt_pool_len", &[I]), rt("sal_rt_pool_capacity", &[I]),
];

const OWN: &[RtSymbolSpec] = &[
    rt("sal_rt_own_new", &[I]), rt("sal_rt_own_mark_child", &[I, I]),
    rt("sal_rt_own_get_word", &[I, I]), rt("sal_rt_own_set_word", &[I, I, I]),
    rt("sal_rt_own_take_child", &[I, I]), rt("sal_rt_own_clone", &[I]),
    rt("sal_rt_own_drop", &[I]), rt("sal_rt_own_make_unique", &[I]),
    rt("sal_rt_own_same", &[I, I]),
];

// Every `Decimal` entry point is checked as an `extern` (any handle may be stale); only the
// conversions out of range report [`TrapCode::Cast`].
const DECIMAL: &[RtSymbolSpec] = &[
    tr(O, "sal_rt_dec_from_int", &[I]), tr(O, "sal_rt_dec_from_u64", &[I]),
    tr(C, "sal_rt_dec_from_scaled", &[I, I]), tr(O, "sal_rt_dec_from_str", &[P, I]),
    tr(C, "sal_rt_dec_from_f64", &[RtTy::F64]), tr(O, "sal_rt_dec_add", &[I, I]),
    tr(O, "sal_rt_dec_sub", &[I, I]), tr(O, "sal_rt_dec_mul", &[I, I]),
    tr(O, "sal_rt_dec_neg", &[I]), tr(O, "sal_rt_dec_eq", &[I, I]),
    tr(O, "sal_rt_dec_lt", &[I, I]), tr(O, "sal_rt_dec_cmp", &[I, I]),
    tr(O, "sal_rt_dec_hash", &[I, I]), tr(O, "sal_rt_dec_mantissa", &[I]),
    tr(O, "sal_rt_dec_scale", &[I]), tr(C, "sal_rt_dec_to_int", &[I]),
    tr(C, "sal_rt_dec_to_u64", &[I]), RtSymbolSpec { ret: RtTy::F64, ..tr(O, "sal_rt_dec_to_f64", &[I]) },
    tr(O, "sal_rt_dec_drop", &[I]), tr(O, "sal_rt_dec_mark", &[]),
    tr(O, "sal_rt_dec_keep", &[I]), tr(O, "sal_rt_dec_release_from", &[I, I]),
];

const BYTES: &[RtSymbolSpec] = &[
    rt("sal_rt_bytes_new", &[]), rt("sal_rt_bytes_drop", &[I]),
    rt("sal_rt_bytes_len", &[I]), rt("sal_rt_bytes_push", &[I, I]),
    tr(B, "sal_rt_bytes_get", &[I, I]), rt("sal_rt_bytes_set", &[I, I, I]),
    rt("sal_rt_bytes_from_str", &[I]), tr(C, "sal_rt_bytes_to_str", &[I]),
    tr(B, "sal_rt_bytes_slice", &[I, I, I]), rt("sal_rt_bytes_append", &[I, I]),
];

const DIRECT_OWN: &[RtSymbolSpec] = &[
    tr(O, "sal_rt_list_push_unique", &[I, I]), tr(O, "sal_rt_list_set_unique", &[I, I, I]),
    tr(O, "sal_rt_map_set_unique", &[I, I, I]), tr(O, "sal_rt_map_remove_unique", &[I, I]),
    tr(O, "sal_rt_set_insert_unique", &[I, I]), tr(O, "sal_rt_set_remove_unique", &[I, I]),
    tr(O, "sal_rt_queue_push_unique", &[I, I]), tr(O, "sal_rt_queue_pop_unique", &[I]),
    tr(O, "sal_rt_list_drop_direct", &[I]), tr(O, "sal_rt_map_drop_direct", &[I]),
    tr(O, "sal_rt_set_drop_direct", &[I]), tr(O, "sal_rt_queue_drop_direct", &[I]),
];

const MULTI_WORD: &[RtSymbolSpec] = &[
    rt("sal_rt_words_clone", &[I]), rt("sal_rt_words_drop", &[I]),
    rt("sal_rt_words_rc", &[I]), rt("sal_rt_words_len", &[I]),
    rt("sal_rt_list_new_words", &[I]), rt("sal_rt_list_push_words", &[I, P, P]),
    tr(B, "sal_rt_list_get_words", &[I, I, P]), rt("sal_rt_list_set_words", &[I, I, P, P]),
    rt("sal_rt_map_new_words", &[I, I]), rt("sal_rt_map_set_words", &[I, P, P, P]),
    rt("sal_rt_map_get_words", &[I, P, P]), rt("sal_rt_map_has_words", &[I, P]),
    rt("sal_rt_map_remove_words", &[I, P]), tr(B, "sal_rt_map_key_at_words", &[I, I, P]),
    tr(B, "sal_rt_map_val_at_words", &[I, I, P]), rt("sal_rt_set_new_words", &[I]),
    rt("sal_rt_set_insert_words", &[I, P]), rt("sal_rt_set_contains_words", &[I, P]),
    rt("sal_rt_set_remove_words", &[I, P]), tr(B, "sal_rt_set_get_at_words", &[I, I, P]),
    rt("sal_rt_queue_new_words", &[I]), rt("sal_rt_queue_push_words", &[I, P, P]),
    rt("sal_rt_queue_pop_words", &[I, P]), rt("sal_rt_queue_peek_words", &[I, P]),
    rt("sal_rt_pool_new_words", &[I, I]), rt("sal_rt_pool_alloc_words", &[I, P, P]),
    rt("sal_rt_pool_get_words", &[I, I, P]), rt("sal_rt_pool_set_words", &[I, I, P, P]),
    rt("sal_rt_pool_free_words", &[I, I]), rt("sal_rt_pool_is_live_words", &[I, I]),
    rt("sal_rt_pool_capacity_words", &[I]), tr(B, "sal_rt_pool_new_bounded_words", &[I, I]),
];

const SECRET: &[RtSymbolSpec] = &[
    RtSymbolSpec { ret: RtTy::Void, ..rt("sal_rt_secret_scrub_str", &[I]) },
    RtSymbolSpec { ret: RtTy::Void, ..rt("sal_rt_secret_scrub_bytes", &[I]) },
    RtSymbolSpec { ret: RtTy::Void, ..rt("sal_rt_own_scrub", &[I]) },
];

// The views a foreign `extern` reads, and the fresh handles a trusted `sal_std_*` extern mints.
const FFI: &[RtSymbolSpec] = &[
    rt("sal_rt_str_data", &[I]), rt("sal_rt_bytes_data", &[I]),
    tr(B, "sal_rt_bytes_from_slice", &[P, I]), tr(C, "sal_rt_str_from_utf8_owned", &[P, I]),
];

/// Every group with its symbol table, in manifest order.
const PARTS: [(RtGroup, &[RtSymbolSpec]); 11] = [
    (RtGroup::Core, CORE),
    (RtGroup::Collections, COLLECTIONS),
    (RtGroup::Ordered, ORDERED),
    (RtGroup::Pool, POOL),
    (RtGroup::Own, OWN),
    (RtGroup::Decimal, DECIMAL),
    (RtGroup::Bytes, BYTES),
    (RtGroup::DirectOwn, DIRECT_OWN),
    (RtGroup::MultiWord, MULTI_WORD),
    (RtGroup::Secret, SECRET),
    (RtGroup::Ffi, FFI),
];

/// Number of entries over all [`PARTS`].
const fn manifest_len() -> usize {
    let (mut n, mut i) = (0, 0);
    while i < PARTS.len() {
        n += PARTS[i].1.len();
        i += 1;
    }
    n
}

// @sace-calls rt
// @sace-calls tr
/// [`PARTS`] as one array, each entry tagged with the group of its table.
const fn flatten<const N: usize>() -> [RtSymbolSpec; N] {
    let mut out = [rt("", &[]); N];
    let (mut i, mut k) = (0, 0);
    while i < PARTS.len() {
        let (group, table) = PARTS[i];
        let mut j = 0;
        while j < table.len() {
            out[k] = RtSymbolSpec { group, ..table[j] };
            k += 1;
            j += 1;
        }
        i += 1;
    }
    out
}

// @sace-calls flatten
// @sace-calls manifest_len
const FLAT: [RtSymbolSpec; manifest_len()] = flatten();

/// Every exported `sal_rt_*` runtime symbol, each listed exactly once, grouped in [`PARTS`] order.
pub const RT_MANIFEST: &[RtSymbolSpec] = &FLAT;

/// The manifest entry of runtime symbol `name` (`None` for anything that is not a `sal_rt_*` export).
#[must_use]
pub fn rt_symbol(name: &str) -> Option<&'static RtSymbolSpec> {
    RT_MANIFEST.iter().find(|spec| spec.name == name)
}

/// The manifest entries of `group`, in manifest order.
pub fn rt_symbols_in(group: RtGroup) -> impl Iterator<Item = &'static RtSymbolSpec> {
    RT_MANIFEST.iter().filter(move |spec| spec.group == group)
}

/// `true` if calling runtime `symbol` only reads or allocates (safe to hoist across pure
/// expressions without observing or mutating container/error/frame state): builtins say so in
/// `BUILTIN_SPECS`; of the remaining `RT_MANIFEST` symbols only string, hash and decimal
/// arithmetic/conversion helpers outside the decimal frame protocol are pure.
#[must_use]
pub fn rt_is_pure_for_hoist(symbol: &str) -> bool {
    if let Some(spec) = sal_core::builtins::lookup_builtin_by_rt(symbol) {
        return spec.pure_for_hoist;
    }
    let Some(spec) = rt_symbol(symbol) else { return false };
    match spec.group {
        RtGroup::Core => symbol.starts_with("sal_rt_str_") || symbol.starts_with("sal_rt_hash_"),
        RtGroup::Decimal => !matches!(symbol, "sal_rt_dec_drop" | "sal_rt_dec_mark" | "sal_rt_dec_keep" | "sal_rt_dec_release_from"),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::{PARTS, RT_MANIFEST, RtGroup, RtTy, TrapCode, rt_symbol, rt_symbols_in};
    use std::collections::BTreeSet;

    #[test]
    fn names_are_unique_runtime_exports() {
        let names: BTreeSet<&str> = RT_MANIFEST.iter().map(|spec| spec.name).collect();
        assert_eq!(names.len(), RT_MANIFEST.len(), "duplicate RT_MANIFEST name");
        for name in names {
            assert!(name.starts_with("sal_rt_"), "{name} is not a sal_rt_* symbol");
            assert!(name.bytes().all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_'), "{name}");
        }
    }

    #[test]
    fn arities_and_types_are_valid_c_signatures() {
        for spec in RT_MANIFEST {
            assert!(spec.params.len() <= 4, "{} takes {} parameters", spec.name, spec.params.len());
            assert!(!spec.params.contains(&RtTy::Void), "{} has a void parameter", spec.name);
            // Only the literal / foreign byte constructors and the `*_words` buffers take pointers.
            let literal = matches!(spec.name, "sal_rt_str_from_utf8" | "sal_rt_dec_from_str" | "sal_rt_bytes_from_slice" | "sal_rt_str_from_utf8_owned");
            let ptr = spec.params.contains(&RtTy::Ptr);
            assert!(!ptr || literal || spec.group == RtGroup::MultiWord, "{} takes a pointer", spec.name);
        }
        let void: Vec<&str> = RT_MANIFEST.iter().filter(|s| s.ret == RtTy::Void).map(|s| s.name).collect();
        assert_eq!(void, ["sal_rt_secret_scrub_str", "sal_rt_secret_scrub_bytes", "sal_rt_own_scrub"]);
        assert_eq!(rt_symbol("sal_rt_dec_from_f64").map(|s| s.params), Some(&[RtTy::F64][..]));
        assert_eq!(rt_symbol("sal_rt_dec_to_f64").map(|s| s.ret), Some(RtTy::F64));
        assert_eq!(rt_symbol("sal_rt_map_set_words").map(|s| s.params.len()), Some(4));
    }

    // @sace-calls rt_symbols_in
    /// Every `RtGroup` variant has exactly one non-empty table, and `flatten` tags each entry
    /// with the group of its table, in table order.
    #[test]
    fn every_group_is_listed_once_non_empty_and_tagged() {
        let groups: BTreeSet<RtGroup> = PARTS.iter().map(|(group, _)| *group).collect();
        assert_eq!(groups.len(), 11, "an RtGroup is missing from PARTS or listed twice");
        let mut total = 0;
        for (group, table) in PARTS {
            assert!(!table.is_empty(), "{group:?} is empty");
            let tagged: Vec<&str> = rt_symbols_in(group).map(|s| s.name).collect();
            let listed: Vec<&str> = table.iter().map(|s| s.name).collect();
            assert_eq!(tagged, listed, "{group:?}");
            total += table.len();
        }
        assert_eq!(total, RT_MANIFEST.len());
        assert!(RT_MANIFEST.iter().all(|s| !s.name.is_empty()), "flatten left a placeholder");
    }

    // @sace-calls rt_symbol
    #[test]
    fn lookup_finds_exactly_the_manifest() {
        for spec in RT_MANIFEST {
            assert_eq!(rt_symbol(spec.name), Some(spec));
        }
        assert_eq!(rt_symbol("sal_rt_missing"), None);
        assert_eq!(rt_symbol("puts"), None);
        assert_eq!(rt_symbol("sal_rt_list_get").map(|s| s.group), Some(RtGroup::Collections));
        assert_eq!(rt_symbol("sal_rt_str_data").map(|s| s.group), Some(RtGroup::Ffi));
        assert_eq!(rt_symbol("sal_rt_bytes_data").map(|s| s.group), Some(RtGroup::Ffi));
        assert_eq!(rt_symbol("sal_rt_bytes_append").map(|s| s.group), Some(RtGroup::Bytes));
    }

    // @sace-calls rt_symbol
    /// Index reads trap `Bounds`, `Decimal` conversions `Cast`, and every `Decimal` and
    /// direct-ownership entry point is a checked `extern`.
    #[test]
    fn trap_metadata_names_the_exact_fault() {
        let trap = |name: &str| rt_symbol(name).and_then(|s| s.trap);
        for name in ["sal_rt_list_get", "sal_rt_bytes_get", "sal_rt_str_byte_at", "sal_rt_str_slice", "sal_rt_map_key_at", "sal_rt_set_get_at"] {
            assert_eq!(trap(name), Some(TrapCode::Bounds), "{name}");
        }
        for name in ["sal_rt_bytes_slice", "sal_rt_bytes_from_slice"] {
            assert_eq!(trap(name), Some(TrapCode::Bounds), "{name}");
        }
        for name in ["sal_rt_dec_to_int", "sal_rt_dec_to_u64", "sal_rt_dec_from_scaled", "sal_rt_dec_from_f64", "sal_rt_bytes_to_str", "sal_rt_str_from_utf8_owned"] {
            assert_eq!(trap(name), Some(TrapCode::Cast), "{name}");
        }
        assert_eq!(trap("sal_rt_dec_add"), Some(TrapCode::Overflow));
        assert_eq!(trap("sal_rt_list_push"), None);
        let checked = |g: RtGroup| rt_symbols_in(g).all(|s| s.trap.is_some());
        assert!(checked(RtGroup::Decimal) && checked(RtGroup::DirectOwn));
    }

    // @sace-calls rt_symbol
    /// `BUILTIN_SPECS` ⊆ `RT_MANIFEST`: every builtin's runtime symbol, and its direct-ownership
    /// twin, is an `i64`-returning export taking exactly one word per SAL parameter.
    #[test]
    fn every_builtin_and_direct_twin_is_exported_with_its_arity() {
        for spec in sal_core::builtins::BUILTIN_SPECS {
            let words = vec![RtTy::I64; spec.arity()];
            let rt = rt_symbol(spec.rt_symbol).map(|rt| (rt.params.to_vec(), rt.ret));
            assert_eq!(rt, Some((words.clone(), RtTy::I64)), "builtin `{}` vs `{}`", spec.name, spec.rt_symbol);
            if let Some(direct) = spec.direct_symbol {
                let twin = rt_symbol(direct).map(|rt| (rt.params.to_vec(), rt.group));
                assert_eq!(twin, Some((words, RtGroup::DirectOwn)), "direct twin `{direct}` of `{}`", spec.name);
            }
        }
        let twins = sal_core::builtins::BUILTIN_SPECS.iter().filter(|s| s.direct_symbol.is_some()).count();
        assert_eq!(twins, rt_symbols_in(RtGroup::DirectOwn).count(), "every DirectOwn export is some builtin's twin");
    }
}
