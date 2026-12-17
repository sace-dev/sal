//! Single declarative registry of core SAL runtime builtins.
//!
//! Used by `sal-core` (type / effect / handle checking), `sal-mir` (monomorphization, lowering,
//! direct ownership, scope releases) and the native / WASM / source backends, so builtin names,
//! signatures, effects, C-ABI runtime symbols, typed container roles and handle semantics live
//! in one canonical table. [`types`] lists the built-in type names, [`effects`] the effects,
//! [`slot_rules`] the container slot limits and [`poly`] the polymorphic helpers.

pub mod effects;
pub mod methods;
pub mod poly;
pub mod slot_rules;
pub mod types;

use ContainerFamily::{List, Map, Pool, Queue, Set};
use ContainerRole::{B, C, E, I, Id, K};

/// How a builtin uses the runtime handle it takes first (or returns, for constructors).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum HandleRole {
    /// No runtime handle (`Decimal` arithmetic).
    None,
    /// Returns a fresh `rc == 1` handle (`R1`).
    Fresh,
    /// Returns another reference to its argument's storage (`rc += 1`, `R2` / `R6`).
    Clone,
    /// Only reads its handle argument and never aliases it.
    Read,
    /// Returns an element borrowed from the container (`R5`): its child handles stay owned there.
    BorrowedRead,
    /// Changes its handle argument in place (copy-on-write while shared); may be a no-op.
    Mutate,
    /// A copy-on-write mutation that always isolates a shared buffer of a live handle.
    SplitMutate,
    /// Frees (or dec-refs) its handle argument (`R8`).
    Drop,
}

impl HandleRole {
    /// The result is a new handle: a constructor or a clone.
    #[must_use]
    pub const fn is_fresh(self) -> bool {
        matches!(self, Self::Fresh | Self::Clone)
    }

    /// Grows, shrinks, overwrites or frees the handle passed first.
    #[must_use]
    pub const fn mutates(self) -> bool {
        matches!(self, Self::Mutate | Self::SplitMutate | Self::Drop)
    }

    /// Only reads the handle passed first.
    #[must_use]
    pub const fn reads(self) -> bool {
        matches!(self, Self::Read | Self::BorrowedRead)
    }
}

/// A typed runtime container family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum ContainerFamily {
    List,
    Map,
    Set,
    Queue,
    Pool,
    Id,
}

impl ContainerFamily {
    pub const ALL: [Self; 6] = [List, Map, Set, Queue, Pool, ContainerFamily::Id];

    /// `(SAL type constructor, runtime symbol prefix)`.
    const fn names(self) -> (&'static str, &'static str) {
        match self {
            List => ("List", "list"),
            Map => ("Map", "map"),
            Set => ("Set", "set"),
            Queue => ("Queue", "queue"),
            Pool => ("Pool", "pool"),
            Self::Id => ("Id", "id"),
        }
    }

    // @sace-calls names
    /// The SAL type constructor (`List`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        self.names().0
    }

    // @sace-calls names
    /// The runtime symbol family (`sal_rt_list_*`).
    #[must_use]
    pub const fn rt_prefix(self) -> &'static str {
        self.names().1
    }

    /// A reference-counted copy-on-write family whose handle a container slot can own as a child.
    #[must_use]
    pub const fn is_cow(self) -> bool {
        matches!(self, List | Map | Set | Queue)
    }

    /// The family named by SAL type constructor `name`.
    #[must_use]
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|f| f.name() == name)
    }

    /// The family of runtime symbol prefix `prefix` (`list`).
    #[must_use]
    pub fn from_rt_prefix(prefix: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|f| f.rt_prefix() == prefix)
    }
}

/// Role of one parameter or the result in a typed container signature.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ContainerRole {
    /// The container itself.
    C,
    /// Element (`List` / `Set` / `Queue` / `Pool`) or `Map` value.
    E,
    /// `Map` key.
    K,
    /// `Int` index, capacity or count.
    I,
    /// `Bool` result.
    B,
    /// `Id<T>` pool handle.
    Id,
}

/// Typed signature of a container builtin: its family and the role of every parameter and the result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ContainerOpSpec {
    pub family: ContainerFamily,
    pub params: &'static [ContainerRole],
    pub ret: ContainerRole,
}

impl ContainerOpSpec {
    /// The op works on an existing container passed first (not a constructor).
    #[must_use]
    pub const fn on_container(self) -> bool {
        matches!(self.params.first(), Some(C))
    }
}

/// Declarative specification of one core SAL runtime builtin.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BuiltinSpec {
    pub name: &'static str,
    pub rt_symbol: &'static str,
    pub params: &'static [(&'static str, &'static str)],
    pub ret: &'static str,
    pub effects: &'static [&'static str],
    /// How the call uses the handle it takes first (or returns).
    pub handle: HandleRole,
    /// The `rc == 1` twin (`*_unique` / `*_drop_direct`) direct ownership may call instead.
    pub direct_symbol: Option<&'static str>,
    /// Family and roles of a typed container op.
    pub container: Option<ContainerOpSpec>,
    /// Bit `i`: argument `i` is stored beyond the call.
    pub stores_arg_mask: u8,
    /// May release stored children (overwrite, remove, pop, drop), so a borrowed read dangles.
    pub releases_children: bool,
    /// Reports bad indices, missing keys, empty queues and dropped, stale or foreign handles
    /// through the sticky error flag, checked (and trapped on) right after the call.
    pub traps_via_error_flag: bool,
    /// Only reads or allocates (no mutation, drop, print or reference-count read).
    pub pure_for_hoist: bool,
}

impl BuiltinSpec {
    #[must_use]
    pub const fn arity(self) -> usize {
        self.params.len()
    }

    /// Argument `idx` is stored beyond the call.
    #[must_use]
    pub const fn stores_arg(self, idx: usize) -> bool {
        idx < 8 && self.stores_arg_mask & (1 << idx) != 0
    }

    // @sace-calls is_fresh
    // @sace-calls mutates
    /// The result is a fresh caller-owned handle: a constructor, a clone, or an element a
    /// mutation moves out of its container (`queuePop`, `R4`).
    #[must_use]
    pub const fn result_owned(self) -> bool {
        self.handle.is_fresh() || (self.handle.mutates() && matches!(self.container, Some(ContainerOpSpec { ret: E, .. })))
    }

    /// `symbol` is this builtin's copy-on-write symbol or its direct twin.
    #[must_use]
    pub fn matches_rt(self, symbol: &str) -> bool {
        self.rt_symbol == symbol || self.direct_symbol == Some(symbol)
    }

    /// The typed container role of parameter `idx`.
    #[must_use]
    pub fn container_role(self, idx: usize) -> Option<ContainerRole> {
        self.container.and_then(|c| c.params.get(idx).copied())
    }

    const fn role(self, handle: HandleRole) -> Self {
        Self { handle, ..self }
    }

    // @sace-calls on_container
    /// A typed container op; one on an existing container checks the error flag.
    const fn on(self, family: ContainerFamily, params: &'static [ContainerRole], ret: ContainerRole) -> Self {
        let op = ContainerOpSpec { family, params, ret };
        Self { container: Some(op), traps_via_error_flag: self.traps_via_error_flag || op.on_container(), ..self }
    }

    const fn direct(self, symbol: &'static str) -> Self {
        Self { direct_symbol: Some(symbol), ..self }
    }

    const fn stores(self, stores_arg_mask: u8) -> Self {
        Self { stores_arg_mask, ..self }
    }

    const fn releases(self) -> Self {
        Self { releases_children: true, ..self }
    }

    const fn traps(self) -> Self {
        Self { traps_via_error_flag: true, ..self }
    }

    const fn writes(self) -> Self {
        Self { pure_for_hoist: false, ..self }
    }
}

const fn b(
    name: &'static str,
    rt_symbol: &'static str,
    params: &'static [(&'static str, &'static str)],
    ret: &'static str,
    effects: &'static [&'static str],
) -> BuiltinSpec {
    let (handle, direct_symbol, container) = (HandleRole::None, None, None);
    let (stores_arg_mask, releases_children, traps_via_error_flag, pure_for_hoist) = (0, false, false, true);
    BuiltinSpec { name, rt_symbol, params, ret, effects, handle, direct_symbol, container, stores_arg_mask, releases_children, traps_via_error_flag, pure_for_hoist }
}

const NO: &[&str] = &[];
const ALLOC: &[&str] = &["alloc"];
const READ: HandleRole = HandleRole::Read;
const BORROW: HandleRole = HandleRole::BorrowedRead;
const FRESH: HandleRole = HandleRole::Fresh;
const CLONE: HandleRole = HandleRole::Clone;
const MUT: HandleRole = HandleRole::Mutate;
const SPLIT: HandleRole = HandleRole::SplitMutate;
const DROP: HandleRole = HandleRole::Drop;
const DEC2: &[(&str, &str)] = &[("left", "Decimal"), ("right", "Decimal")];

/// Pure reads of strings, bytes and decimals.
const SCALAR_READS: &[BuiltinSpec] = &[
    b("stringLength", "sal_rt_str_len", &[("text", "String")], "Int", NO).role(READ),
    b("stringByteAt", "sal_rt_str_byte_at", &[("text", "String"), ("index", "Int")], "Int", NO).role(READ).traps(),
    b("stringEquals", "sal_rt_str_eq", &[("left", "String"), ("right", "String")], "Bool", NO).role(READ),
    b("bytesLength", "sal_rt_bytes_len", &[("data", "Bytes")], "Int", NO).role(READ),
    b("bytesGet", "sal_rt_bytes_get", &[("data", "Bytes"), ("index", "Int")], "UInt8", NO).role(READ).traps(),
    b("decimalFromInt", "sal_rt_dec_from_int", &[("value", "Int")], "Decimal", NO).traps(),
    b("decimalFromScaled", "sal_rt_dec_from_scaled", &[("mantissa", "Int"), ("scale", "Int")], "Decimal", NO).traps(),
    b("decimalAdd", "sal_rt_dec_add", DEC2, "Decimal", NO).traps(),
    b("decimalSub", "sal_rt_dec_sub", DEC2, "Decimal", NO).traps(),
    b("decimalMul", "sal_rt_dec_mul", DEC2, "Decimal", NO).traps(),
    b("decimalEquals", "sal_rt_dec_eq", DEC2, "Bool", NO).traps(),
    b("decimalLessThan", "sal_rt_dec_lt", DEC2, "Bool", NO).traps(),
    b("decimalMantissa", "sal_rt_dec_mantissa", &[("value", "Decimal")], "Int", NO).traps(),
    b("decimalScale", "sal_rt_dec_scale", &[("value", "Decimal")], "Int", NO).traps(),
];

/// Container queries and borrowed element reads (reference counts are not hoistable).
const CONTAINER_READS: &[BuiltinSpec] = &[
    b("listLength", "sal_rt_list_len", &[("list", "Int")], "Int", NO).role(READ).on(List, &[C], I),
    b("listGet", "sal_rt_list_get", &[("list", "Int"), ("index", "Int")], "Int", NO).role(BORROW).on(List, &[C, I], E),
    b("listRefCount", "sal_rt_list_rc", &[("list", "Int")], "Int", NO).role(READ).on(List, &[C], I).writes(),
    b("poolGet", "sal_rt_pool_get", &[("pool", "Int"), ("id", "Int")], "Int", NO).role(BORROW).on(Pool, &[C, Id], E),
    b("poolIsLive", "sal_rt_pool_is_live", &[("pool", "Int"), ("id", "Int")], "Bool", NO).role(READ).on(Pool, &[C, Id], B),
    b("poolLength", "sal_rt_pool_len", &[("pool", "Int")], "Int", NO).role(READ).on(Pool, &[C], I),
    b("poolCapacity", "sal_rt_pool_capacity", &[("pool", "Int")], "Int", NO).role(READ).on(Pool, &[C], I),
    b("mapGet", "sal_rt_map_get", &[("map", "Int"), ("key", "Int")], "Int", NO).role(BORROW).on(Map, &[C, K], E),
    b("mapHas", "sal_rt_map_has", &[("map", "Int"), ("key", "Int")], "Bool", NO).role(READ).on(Map, &[C, K], B),
    b("mapLength", "sal_rt_map_len", &[("map", "Int")], "Int", NO).role(READ).on(Map, &[C], I),
    b("mapRefCount", "sal_rt_map_rc", &[("map", "Int")], "Int", NO).role(READ).on(Map, &[C], I).writes(),
    b("mapKeyAt", "sal_rt_map_key_at", &[("map", "Int"), ("index", "Int")], "Int", NO).role(READ).on(Map, &[C, I], K),
    b("mapValAt", "sal_rt_map_val_at", &[("map", "Int"), ("index", "Int")], "Int", NO).role(BORROW).on(Map, &[C, I], E),
    b("setRefCount", "sal_rt_set_rc", &[("set", "Int")], "Int", NO).role(READ).on(Set, &[C], I).writes(),
    b("setContains", "sal_rt_set_contains", &[("set", "Int"), ("value", "Int")], "Bool", NO).role(READ).on(Set, &[C, E], B),
    b("setLength", "sal_rt_set_len", &[("set", "Int")], "Int", NO).role(READ).on(Set, &[C], I),
    b("setGetAt", "sal_rt_set_get_at", &[("set", "Int"), ("index", "Int")], "Int", NO).role(READ).on(Set, &[C, I], E),
    b("queueRefCount", "sal_rt_queue_rc", &[("queue", "Int")], "Int", NO).role(READ).on(Queue, &[C], I).writes(),
    b("queuePeek", "sal_rt_queue_peek", &[("queue", "Int")], "Int", NO).role(BORROW).on(Queue, &[C], E),
    b("queueLength", "sal_rt_queue_len", &[("queue", "Int")], "Int", NO).role(READ).on(Queue, &[C], I),
];

// @sace-calls b
// @sace-calls role
// @sace-calls on
// @sace-calls direct
// @sace-calls stores
// @sace-calls releases
// @sace-calls traps
// @sace-calls writes
/// `alloc` lifecycle of strings, bytes, lists and pools.
const LIFECYCLE: &[BuiltinSpec] = &[
    b("stringSlice", "sal_rt_str_slice", &[("text", "String"), ("start", "Int"), ("end", "Int")], "String", ALLOC).role(FRESH).traps(),
    b("stringConcat", "sal_rt_str_concat", &[("left", "String"), ("right", "String")], "String", ALLOC).role(FRESH),
    b("bytesNew", "sal_rt_bytes_new", &[], "Bytes", ALLOC).role(FRESH),
    b("bytesDrop", "sal_rt_bytes_drop", &[("data", "Bytes")], "Bool", ALLOC).role(DROP).writes(),
    b("bytesPush", "sal_rt_bytes_push", &[("data", "Bytes"), ("byte", "UInt8")], "Int", ALLOC).role(MUT).stores(0b10).writes(),
    b("bytesSet", "sal_rt_bytes_set", &[("data", "Bytes"), ("index", "Int"), ("byte", "UInt8")], "Bool", ALLOC).role(MUT).stores(0b100).writes(),
    b("bytesFromString", "sal_rt_bytes_from_str", &[("text", "String")], "Bytes", ALLOC).role(FRESH),
    b("bytesToString", "sal_rt_bytes_to_str", &[("data", "Bytes")], "String", ALLOC).role(FRESH).traps(),
    b("bytesSlice", "sal_rt_bytes_slice", &[("data", "Bytes"), ("start", "Int"), ("end", "Int")], "Bytes", ALLOC).role(FRESH).traps(),
    b("bytesAppend", "sal_rt_bytes_append", &[("dst", "Bytes"), ("src", "Bytes")], "Int", ALLOC).role(MUT).writes(),
    b("listNew", "sal_rt_list_new", &[], "Int", ALLOC).role(FRESH).on(List, &[], C),
    b("listClone", "sal_rt_list_clone", &[("list", "Int")], "Int", ALLOC).role(CLONE).on(List, &[C], C),
    b("listDrop", "sal_rt_list_drop", &[("list", "Int")], "Bool", ALLOC).role(DROP).on(List, &[C], B).direct("sal_rt_list_drop_direct").releases().writes(),
    b("listPush", "sal_rt_list_push", &[("list", "Int"), ("value", "Int")], "Int", ALLOC)
        .role(SPLIT).on(List, &[C, E], I).direct("sal_rt_list_push_unique").stores(0b10).writes(),
    b("listSet", "sal_rt_list_set", &[("list", "Int"), ("index", "Int"), ("value", "Int")], "Bool", ALLOC)
        .role(MUT).on(List, &[C, I, E], B).direct("sal_rt_list_set_unique").stores(0b100).releases().writes(),
    b("poolNew", "sal_rt_pool_new", &[], "Int", ALLOC).role(FRESH).on(Pool, &[], C),
    b("poolNewBounded", "sal_rt_pool_new_bounded", &[("capacity", "Int")], "Int", ALLOC).role(FRESH).on(Pool, &[I], C).traps(),
    b("poolAlloc", "sal_rt_pool_alloc", &[("pool", "Int"), ("value", "Int")], "Int", ALLOC).role(MUT).on(Pool, &[C, E], Id).stores(0b10).writes(),
    b("poolSet", "sal_rt_pool_set", &[("pool", "Int"), ("id", "Int"), ("value", "Int")], "Bool", ALLOC)
        .role(MUT).on(Pool, &[C, Id, E], B).stores(0b100).releases().writes(),
    b("poolFree", "sal_rt_pool_free", &[("pool", "Int"), ("id", "Int")], "Bool", ALLOC).role(MUT).on(Pool, &[C, Id], B).releases().writes(),
    b("poolDrop", "sal_rt_pool_drop", &[("pool", "Int")], "Bool", ALLOC).role(DROP).on(Pool, &[C], B).releases().writes(),
];

/// `alloc` lifecycle of maps, sets and queues, then `io`.
const KEYED_LIFECYCLE: &[BuiltinSpec] = &[
    b("mapNew", "sal_rt_map_new", &[], "Int", ALLOC).role(FRESH).on(Map, &[], C),
    b("mapClone", "sal_rt_map_clone", &[("map", "Int")], "Int", ALLOC).role(CLONE).on(Map, &[C], C),
    b("mapDrop", "sal_rt_map_drop", &[("map", "Int")], "Bool", ALLOC).role(DROP).on(Map, &[C], B).direct("sal_rt_map_drop_direct").releases().writes(),
    b("mapSet", "sal_rt_map_set", &[("map", "Int"), ("key", "Int"), ("value", "Int")], "Int", ALLOC)
        .role(SPLIT).on(Map, &[C, K, E], I).direct("sal_rt_map_set_unique").stores(0b110).releases().writes(),
    b("mapRemove", "sal_rt_map_remove", &[("map", "Int"), ("key", "Int")], "Bool", ALLOC)
        .role(MUT).on(Map, &[C, K], B).direct("sal_rt_map_remove_unique").releases().writes(),
    b("setNew", "sal_rt_set_new", &[], "Int", ALLOC).role(FRESH).on(Set, &[], C),
    b("setClone", "sal_rt_set_clone", &[("set", "Int")], "Int", ALLOC).role(CLONE).on(Set, &[C], C),
    b("setDrop", "sal_rt_set_drop", &[("set", "Int")], "Bool", ALLOC).role(DROP).on(Set, &[C], B).direct("sal_rt_set_drop_direct").releases().writes(),
    b("setInsert", "sal_rt_set_insert", &[("set", "Int"), ("value", "Int")], "Int", ALLOC)
        .role(MUT).on(Set, &[C, E], I).direct("sal_rt_set_insert_unique").stores(0b10).writes(),
    b("setRemove", "sal_rt_set_remove", &[("set", "Int"), ("value", "Int")], "Bool", ALLOC)
        .role(MUT).on(Set, &[C, E], B).direct("sal_rt_set_remove_unique").releases().writes(),
    b("queueNew", "sal_rt_queue_new", &[], "Int", ALLOC).role(FRESH).on(Queue, &[], C),
    b("queueClone", "sal_rt_queue_clone", &[("queue", "Int")], "Int", ALLOC).role(CLONE).on(Queue, &[C], C),
    b("queueDrop", "sal_rt_queue_drop", &[("queue", "Int")], "Bool", ALLOC).role(DROP).on(Queue, &[C], B).direct("sal_rt_queue_drop_direct").releases().writes(),
    b("queuePush", "sal_rt_queue_push", &[("queue", "Int"), ("value", "Int")], "Int", ALLOC)
        .role(SPLIT).on(Queue, &[C, E], I).direct("sal_rt_queue_push_unique").stores(0b10).writes(),
    b("queuePop", "sal_rt_queue_pop", &[("queue", "Int")], "Int", ALLOC).role(MUT).on(Queue, &[C], E).direct("sal_rt_queue_pop_unique").releases().writes(),
    b("printInt", "sal_rt_io_print_i64", &[("value", "Int")], "Int", &["io"]).writes(),
    b("printText", "sal_rt_io_print_str", &[("text", "String")], "Int", &["io"]).role(READ).writes(),
];

/// The four groups in canonical order: pure reads, `alloc` lifecycle, then `io`.
const PARTS: [&[BuiltinSpec]; 4] = [SCALAR_READS, CONTAINER_READS, LIFECYCLE, KEYED_LIFECYCLE];

const fn specs_len() -> usize {
    let (mut i, mut n) = (0, 0);
    while i < PARTS.len() {
        n += PARTS[i].len();
        i += 1;
    }
    n
}

const fn flatten<const N: usize>() -> [BuiltinSpec; N] {
    let mut out = [b("", "", &[], "", NO); N];
    let (mut part, mut k) = (0, 0);
    while part < PARTS.len() {
        let mut i = 0;
        while i < PARTS[part].len() {
            out[k] = PARTS[part][i];
            k += 1;
            i += 1;
        }
        part += 1;
    }
    out
}

// @sace-calls specs_len
// @sace-calls flatten
const FLAT: [BuiltinSpec; specs_len()] = flatten();

/// All core SAL runtime builtins in canonical order: pure reads, `alloc` lifecycle, then `io`.
pub const BUILTIN_SPECS: &[BuiltinSpec] = &FLAT;

const fn count_direct(split_only: bool) -> usize {
    let (mut i, mut n) = (0, 0);
    while i < FLAT.len() {
        let spec = FLAT[i];
        if spec.direct_symbol.is_some() && (!split_only || spec.handle as u8 == HandleRole::SplitMutate as u8) {
            n += 1;
        }
        i += 1;
    }
    n
}

const fn direct_pairs<const N: usize>(split_only: bool) -> [(&'static str, &'static str); N] {
    let mut out = [("", ""); N];
    let (mut i, mut k) = (0, 0);
    while i < FLAT.len() {
        let spec = FLAT[i];
        if let Some(direct) = spec.direct_symbol
            && (!split_only || spec.handle as u8 == HandleRole::SplitMutate as u8)
        {
            out[k] = (spec.rt_symbol, direct);
            k += 1;
        }
        i += 1;
    }
    out
}

// @sace-calls count_direct
// @sace-calls direct_pairs
/// Every copy-on-write / dec-ref container symbol and its `rc == 1` twin, in table order.
pub const DIRECT_RT_PAIRS: [(&str, &str); count_direct(false)] = direct_pairs(false);

/// The [`HandleRole::SplitMutate`] subset of [`DIRECT_RT_PAIRS`].
pub const SPLITTING_RT_PAIRS: [(&str, &str); count_direct(true)] = direct_pairs(true);

/// Look up a core SAL runtime builtin specification by SAL name.
#[must_use]
pub fn lookup_builtin(name: &str) -> Option<BuiltinSpec> {
    BUILTIN_SPECS.iter().copied().find(|spec| spec.name == name)
}

/// Look up a core SAL runtime builtin by its copy-on-write runtime symbol or its direct twin.
#[must_use]
pub fn lookup_builtin_by_rt(symbol: &str) -> Option<BuiltinSpec> {
    BUILTIN_SPECS.iter().copied().find(|spec| spec.matches_rt(symbol))
}

pub mod float_math;
