//! Lazily emitted WebAssembly 1.0 linear-memory heap: allocator, COW handle table, and sticky
//! runtime-flag helpers, shared by every container family (`String`, `Bytes`, `Own`, `List`,
//! `Map` / `Set`, `Queue` / `Pool`).
//!
//! Zero-alloc invariant: a module whose lowered bodies never `call_internal` a heap helper gets
//! no heap global, no heap helper, and no extra byte ([`HeapRegistry::is_used`] is `false`).
//!
//! Linear-memory layout when the heap is used:
//! - `[0, stack_bytes)`: downward-growing shadow call stack (unchanged);
//! - `[stack_bytes, stack_bytes + rodata_len)`: immutable `rodata` (unchanged);
//! - `[heap_base, memory.size * 65_536)`: dynamic heap, `heap_base = align8(stack_bytes +
//!   rodata_len)`; initial pages cover `heap_base + HEAP_SLACK`, and `memory.grow` extends it
//!   on demand up to `max_pages`, trapping (`unreachable` through `$trap_wipe`) on OOM or on any
//!   size overflow. Host views and `edit` / `sret` spans stay confined below `stack_bytes`.
//!
//! Heap globals (indices after `$sp` = 0 and `$top` = 1): [`HEAP_BUMP`], [`HEAP_FREE`],
//! [`HTAB_PTR`], [`HTAB_CAP`], [`HTAB_FREE`], [`LIVE_ALLOCS`], [`LIVE_STRINGS`], [`STICKY_TRAP`],
//! plus [`POOL_GEN`] only in modules that mint `Pool` ids.
//!
//! Extension point for container families: add a `&[HeapHelperSpec]` slice to [`FAMILIES`] and
//! call helpers by name with `CodeBuf::call_internal`; a helper named after a `sal_rt_*` symbol
//! implements that runtime builtin in lowered code ([`rt_heap_helper`]). [`HeapRegistry::resolve`]
//! pulls in every helper a requested body calls (transitively), so a family never lists its
//! dependencies.

#[path = "heap_alloc.rs"]
pub(crate) mod heap_alloc;

#[path = "heap_handles.rs"]
pub(crate) mod heap_handles;

#[path = "heap_map.rs"]
pub(crate) mod heap_map;

#[path = "heap_map_child.rs"]
pub(crate) mod heap_map_child;

#[path = "heap_map_core.rs"]
pub(crate) mod heap_map_core;

#[path = "heap_map_life.rs"]
pub(crate) mod heap_map_life;

#[path = "heap_map_ops.rs"]
pub(crate) mod heap_map_ops;

#[path = "heap_words_keyed.rs"]
pub(crate) mod heap_words_keyed;

#[path = "heap_words_common.rs"]
pub(crate) mod heap_words_common;

#[path = "heap_words_seq.rs"]
pub(crate) mod heap_words_seq;

#[path = "heap_words_pool.rs"]
pub(crate) mod heap_words_pool;

#[path = "heap_words_lower.rs"]
pub(crate) mod heap_words_lower;

#[path = "heap_mem.rs"]
pub(crate) mod heap_mem;

#[path = "heap_pool.rs"]
pub(crate) mod heap_pool;

#[path = "heap_queue.rs"]
pub(crate) mod heap_queue;

#[path = "heap_own.rs"]
pub(crate) mod heap_own;

#[path = "heap_release.rs"]
pub(crate) mod heap_release;

#[path = "heap_bytes.rs"]
pub(crate) mod heap_bytes;

#[path = "heap_str.rs"]
pub(crate) mod heap_str;

use super::checked::TrapExit;
use super::encode::{CallTarget, CodeBuf, ExportKind, FuncBody, FuncType, RawFuncBody, STACK_INIT_BYTES, ValType, encode_wasm_module, intern_func_type};
use super::{MAX_WASM_MEMORY_PAGES, MIN_WASM_MEMORY_PAGES, WASM_PAGE_BYTES, WasmError, entry};
use super::lower::WasmEmitter;
use super::lower_ctrl::PlaceRef;
use sal_mir::mir::secret_scrub::ScrubOp;
use sal_mir::mir::{MirExpr, MirModule, MirPlace, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// `mut i32` bump pointer: header address of the next fresh block (starts at `heap_base`).
pub(crate) const HEAP_BUMP: u32 = 2;

/// `mut i32` free-list head (payload pointer of the first free block, `0` = empty).
pub(crate) const HEAP_FREE: u32 = 3;

/// `mut i32` handle table base pointer (`0` until the first `HandleNew`).
pub(crate) const HTAB_PTR: u32 = 4;

/// `mut i32` handle slots allocated in the table.
pub(crate) const HTAB_CAP: u32 = 5;

/// `mut i32` first free handle id (`0` = table full).
pub(crate) const HTAB_FREE: u32 = 6;

/// `mut i64` live non-`String` handles (`sal_rt_live_allocations`).
pub(crate) const LIVE_ALLOCS: u32 = 7;

/// `mut i64` live `String` handles (`sal_rt_live_strings`).
pub(crate) const LIVE_STRINGS: u32 = 8;

/// `mut i64` sticky `TrapCode` (`1..=6`, `0` = none) of the runtime error flag.
pub(crate) const STICKY_TRAP: u32 = 9;

/// `mut i64` next `Pool` generation, present only when [`heap_pool::POOL_FRESH_GEN`] is emitted.
pub(crate) const POOL_GEN: u32 = 10;

/// Block header bytes before every payload: `[size_u32, next_or_magic_u32]`.
pub(crate) const BLOCK_HEADER: i32 = 8;

/// Second header word of a live block (odd, so it never equals an 8-aligned free-list link).
pub(crate) const BLOCK_LIVE: i32 = 0x5A1A_110D;

/// Largest payload one `HeapAlloc` may request.
pub(crate) const MAX_ALLOC: i32 = 0x7FFF_0000;

/// Heap bytes the initial memory reserves above `heap_base`.
pub(crate) const HEAP_SLACK: u32 = 4096;

/// Handle slot layout: `[tag, rc, ptr, len, cap, aux, gen, _pad]` little-endian `u32`s at
/// `htab_ptr + (index - 1) * slot::BYTES`, where a handle is `(gen << 32) | index`. `ptr` is `0`
/// or an owned heap block (freed with the slot); `len` / `cap` / `aux` belong to the container
/// family of `tag`. `gen` (never `0` once minted) survives a free and is bumped on every reuse,
/// so a stale handle to a recycled slot no longer matches it.
#[allow(dead_code, reason = "container families consume the slot fields they own")]
pub(crate) mod slot {
    pub(crate) const BYTES: i32 = 32;
    pub(crate) const TAG: u32 = 0;
    pub(crate) const RC: u32 = 4;
    pub(crate) const PTR: u32 = 8;
    pub(crate) const LEN: u32 = 12;
    pub(crate) const CAP: u32 = 16;
    pub(crate) const AUX: u32 = 20;
    pub(crate) const GEN: u32 = 24;
}

/// Handle tags (slot word 0). A free slot has [`tag::FREE`] and keeps the next free handle id in
/// its `rc` word; [`tag::ANY`] is only an `expected_tag` wildcard (any live tag). `String`
/// handles count in `$live_strings`, every other tag in `$live_allocs`.
#[allow(dead_code, reason = "container families consume the tags they own")]
pub(crate) mod tag {
    pub(crate) const FREE: i32 = 0;
    pub(crate) const STR: i32 = 1;
    pub(crate) const BYTES: i32 = 2;
    pub(crate) const LIST: i32 = 3;
    pub(crate) const MAP: i32 = 4;
    pub(crate) const SET: i32 = 5;
    pub(crate) const QUEUE: i32 = 6;
    pub(crate) const POOL: i32 = 7;
    pub(crate) const OWN: i32 = 8;
    pub(crate) const WORDS_LIST: i32 = 9;
    pub(crate) const WORDS_MAP: i32 = 10;
    pub(crate) const WORDS_SET: i32 = 11;
    pub(crate) const WORDS_QUEUE: i32 = 12;
    pub(crate) const WORDS_POOL: i32 = 13;
    pub(crate) const MAX: i32 = WORDS_POOL;
    pub(crate) const ANY: i32 = -1;
}

/// Build-time parameters every heap helper body is specialised on.
#[derive(Debug, Clone, Copy)]
pub(crate) struct HeapEnv {
    pub(crate) heap_base: u32,
    pub(crate) max_pages: u32,
    /// Defined index of `$trap_wipe` (every heap trap wipes live SAL frames first).
    pub(crate) wipe_fn: u32,
    /// Tag bits (`1 << tag`) the release dispatch covers ([`heap_release::live_tags`]); set by
    /// [`HeapRegistry::resolve`], so callers pass `0`.
    pub(crate) live_tags: u32,
}

impl HeapEnv {
    pub(crate) const fn exit(&self) -> TrapExit {
        TrapExit { dec_mark: None, wipe_fn: self.wipe_fn }
    }
}

/// One lazily emitted internal heap helper: its call name, signature, extra locals (after the
/// params), and body builder.
pub(crate) struct HeapHelperSpec {
    pub(crate) name: &'static str,
    pub(crate) params: &'static [ValType],
    pub(crate) results: &'static [ValType],
    pub(crate) locals: &'static [(u32, ValType)],
    pub(crate) build: fn(&mut CodeBuf, &HeapEnv),
}

/// Every heap helper family; container families append their slice here.
static FAMILIES: &[&[HeapHelperSpec]] = &[
    heap_alloc::ALLOC_HELPERS, heap_mem::MEM_HELPERS, heap_handles::HANDLE_HELPERS, heap_handles::RT_HELPERS, heap_own::OWN_HELPERS, heap_queue::QUEUE_HELPERS, heap_pool::POOL_HELPERS,
    heap_map_core::KEYED_CORE_HELPERS, heap_map_life::KEYED_LIFE_HELPERS, heap_map_child::KEYED_CHILD_HELPERS,
    heap_map_ops::KEYED_OP_HELPERS, heap_map::MAP_HELPERS, heap_map::SET_HELPERS, heap_map_rt::MAP_RT_HELPERS, heap_words_keyed::WORDS_KEYED_HELPERS,
    heap_words_common::CHILD_HELPERS, heap_words_common::WORDS_RT_HELPERS, heap_words_seq::SEQ_HELPERS, heap_words_pool::POOL_WORDS_HELPERS,
    heap_list::LIST_HELPERS, heap_str::STR_HELPERS, heap_bytes::BYTES_HELPERS, heap_release::RELEASE_HELPERS,
];

fn heap_spec(name: &str) -> Option<&'static HeapHelperSpec> {
    FAMILIES.iter().flat_map(|f| f.iter()).find(|s| s.name == name)
}

// @sace-calls heap_spec
/// The heap helper named after runtime `symbol` (an `extern`-declared `sal_rt_*` call or a
/// secret scrub symbol), if a family implements it.
pub(crate) fn rt_named_helper(symbol: &str) -> Option<&'static str> {
    symbol.starts_with("sal_rt_").then(|| heap_spec(symbol)).flatten().map(|s| s.name)
}

// @sace-calls heap_spec
// @sace-calls words_op_plan
/// The heap helper implementing runtime builtin `symbol` called with `args` for a `ret` result
/// (helpers are named after their `sal_rt_*` symbol), or `None` when no family implements it or
/// the call is a `SAL-7` multi-word container op (lowered by `heap_words_lower.rs` instead).
pub(crate) fn rt_heap_helper(mir: &MirModule, symbol: &str, args: &[MirExpr], ret: &MirType) -> Option<&'static str> {
    if !symbol.starts_with("sal_rt_") {
        return None;
    }
    let spec = heap_spec(symbol)?;
    let tys: Vec<&MirType> = args.iter().map(|a| &a.ty).collect();
    sal_mir::lower_abi::words_op_plan(mir, symbol, &tys, ret).is_none().then_some(spec.name)
}

/// First heap byte above the shadow stack and `rodata` (8-byte aligned).
pub(crate) const fn heap_base(stack_bytes: u32, rodata_len: u32) -> u32 {
    stack_bytes.saturating_add(rodata_len).saturating_add(7) & !7
}

/// The transitive closure of the heap helpers a module calls, with their built bodies.
pub(crate) struct HeapRegistry {
    env: HeapEnv,
    bodies: BTreeMap<&'static str, (&'static HeapHelperSpec, CodeBuf)>,
}

impl HeapRegistry {
    // @sace-calls closure
    // @sace-calls live_tags
    /// Resolves every heap helper named in `requested` plus each helper their bodies call; the
    /// scope-exit release is re-specialised until it covers every tag the module can hold.
    pub(crate) fn resolve(requested: &BTreeSet<&'static str>, env: HeapEnv) -> Self {
        let mut env = HeapEnv { live_tags: 0, ..env };
        loop {
            let bodies = Self::closure(requested, &env);
            let tags = heap_release::live_tags(bodies.keys().copied()) | env.live_tags;
            if tags == env.live_tags || !bodies.contains_key(heap_str::RT_RELEASE) {
                return Self { env, bodies };
            }
            env.live_tags = tags;
        }
    }

    // @sace-calls heap_spec
    // @sace-calls internal_calls
    /// The transitive closure of `requested` built for `env`.
    fn closure(requested: &BTreeSet<&'static str>, env: &HeapEnv) -> BTreeMap<&'static str, (&'static HeapHelperSpec, CodeBuf)> {
        let mut bodies = BTreeMap::new();
        let mut work: Vec<&'static HeapHelperSpec> = requested.iter().filter_map(|n| heap_spec(n)).collect();
        while let Some(spec) = work.pop() {
            if bodies.contains_key(spec.name) {
                continue;
            }
            let mut code = CodeBuf::new();
            (spec.build)(&mut code, env);
            work.extend(code.internal_calls().filter(|n| !bodies.contains_key(n)).filter_map(heap_spec));
            bodies.insert(spec.name, (spec, code));
        }
        bodies
    }

    pub(crate) fn is_used(&self) -> bool {
        !self.bodies.is_empty()
    }

    /// `true` when `$trap_wipe` must run [`heap_release::HEAP_SCRUB_SECRETS`] (it was resolved).
    pub(crate) fn scrubs_secrets(&self) -> bool {
        self.bodies.contains_key(heap_release::HEAP_SCRUB_SECRETS)
    }

    /// Heap globals (`(type, init)` after `$sp` / `$top`); empty when the heap is unused.
    pub(crate) fn globals(&self) -> Vec<(ValType, i64)> {
        if !self.is_used() {
            return Vec::new();
        }
        let mut g = vec![(ValType::I32, i64::from(self.env.heap_base))];
        g.extend([(ValType::I32, 0); 4]);
        g.extend([(ValType::I64, 0); 3]);
        if self.bodies.contains_key(heap_pool::POOL_FRESH_GEN) {
            g.push((ValType::I64, heap_pool::GEN_START));
        }
        g
    }

    /// Initial memory pages: `pages`, raised to cover `heap_base + HEAP_SLACK` when used.
    ///
    /// # Errors
    /// [`WasmError::Module`] when the heap's initial reservation exceeds `max_pages`.
    pub(crate) fn memory_pages(&self, pages: u32) -> Result<u32, WasmError> {
        if !self.is_used() {
            return Ok(pages);
        }
        let need = u64::from(self.env.heap_base).saturating_add(u64::from(HEAP_SLACK)).div_ceil(u64::from(WASM_PAGE_BYTES));
        let need = u32::try_from(need).unwrap_or(u32::MAX);
        if need > self.env.max_pages {
            return Err(WasmError::Module(format!("WASM heap base {} needs {need} page(s), above the {} page cap", self.env.heap_base, self.env.max_pages)));
        }
        Ok(pages.max(need))
    }

    /// Appends the helper bodies (name order) and records their defined indices in `indices`.
    pub(crate) fn append(self, types: &mut Vec<FuncType>, type_indices: &mut Vec<u32>, raw: &mut Vec<RawFuncBody>, indices: &mut BTreeMap<&'static str, u32>) {
        for (name, (spec, code)) in self.bodies {
            let ft = FuncType { params: spec.params.to_vec(), results: spec.results.to_vec() };
            type_indices.push(intern_func_type(types, ft));
            indices.insert(name, u32::try_from(raw.len()).unwrap_or(u32::MAX));
            raw.push(RawFuncBody { locals: spec.locals.to_vec(), code });
        }
    }
}

// @sace-calls heap_spec
// @sace-calls frame_helpers
// @sace-calls resolve
// @sace-calls memory_pages
// @sace-calls append
// @sace-calls globals
// @sace-calls resolve_calls
// @sace-calls scrubs_secrets
/// Test hook: a module with no SAL code whose exports are `memory` plus each requested heap
/// helper under its own name (64 KiB stack, `heap_base = 65_536`, growth capped at `max_pages`).
///
/// # Errors
/// [`WasmError::Module`] for an unknown helper name or a `max_pages` outside `2..=1024`.
#[doc(hidden)]
pub fn compile_heap_probe_module(helpers: &[&str], max_pages: u32) -> Result<Vec<u8>, WasmError> {
    if !(MIN_WASM_MEMORY_PAGES + 1..=MAX_WASM_MEMORY_PAGES).contains(&max_pages) {
        return Err(WasmError::Module(format!("invalid heap probe max pages `{max_pages}`")));
    }
    let stack_bytes = STACK_INIT_BYTES.unsigned_abs();
    let env = HeapEnv { heap_base: stack_bytes, max_pages, wipe_fn: entry::TRAP_WIPE, live_tags: 0 };
    let mut requested = BTreeSet::new();
    for h in helpers {
        requested.insert(heap_spec(h).ok_or_else(|| WasmError::Module(format!("unknown heap helper `{h}`")))?.name);
    }
    let reg = HeapRegistry::resolve(&requested, env);
    let (globals, pages) = (reg.globals(), reg.memory_pages(1)?);
    let (mut types, mut type_indices, mut raw) = (Vec::new(), Vec::new(), Vec::new());
    for (t, body) in entry::frame_helpers(&mut types, 0, reg.scrubs_secrets()) {
        type_indices.push(t);
        raw.push(body);
    }
    let mut indices = BTreeMap::new();
    reg.append(&mut types, &mut type_indices, &mut raw, &mut indices);
    let mut bodies = Vec::with_capacity(raw.len());
    for r in &raw {
        let code = r.code.resolve_calls(|t| match t {
            CallTarget::Defined(d) => Ok(*d),
            CallTarget::Internal(n) => indices.get(n).copied().ok_or_else(|| WasmError::Module(format!("unresolved heap helper `{n}`"))),
            CallTarget::Import(n) => Err(WasmError::Module(format!("heap probe cannot import `{n}`"))),
        })?;
        bodies.push(FuncBody { locals: r.locals.clone(), code });
    }
    let mut exports = vec![("memory", ExportKind::Memory, 0)];
    for name in &requested {
        exports.push((*name, ExportKind::Func, indices.get(name).copied().unwrap_or_default()));
    }
    Ok(encode_wasm_module(&types, &[], &type_indices, &exports, &bodies, &[], pages, stack_bytes, &globals))
}

#[path = "heap_list.rs"]
pub(crate) mod heap_list;

#[path = "heap_list_lower.rs"]
pub(crate) mod heap_list_lower;

#[path = "heap_map_rt.rs"]
pub(crate) mod heap_map_rt;

impl WasmEmitter<'_> {
    // @sace-calls rt_named_helper
    // @sace-calls place_ref
    // @sace-calls push_loc_base
    /// Phase 1 of a secret `Drop` ([`ScrubOp::RuntimeScrub`]): marks each secret handle buffer
    /// of `place` through the heap helper named after its scrub symbol, so the final release
    /// zero-scrubs it. Guarded or nested scrubs (`Own` payloads, choice fields) and families
    /// without such a helper fail closed instead of going unscrubbed.
    pub(crate) fn heap_runtime_scrubs(&mut self, place: &MirPlace, ops: &[ScrubOp]) -> Result<(), WasmError> {
        for op in ops {
            if !self.heap_mark_one(place, op)? {
                return self.fail("`Secret` handle buffers and `Own` boxes cannot be scrubbed: they need the SAL heap runtime, which WebAssembly 1.0 builds do not link");
            }
        }
        Ok(())
    }

    // @sace-calls rt_named_helper
    // @sace-calls place_ref
    // @sace-calls push_loc_base
    /// Calls the mark helper of one unguarded [`ScrubOp::RuntimeScrub`] on its handle in `place`;
    /// `false` when it has none (guarded, nested, or an `Own` box). Other ops are a no-op `true`.
    fn heap_mark_one(&mut self, place: &MirPlace, op: &ScrubOp) -> Result<bool, WasmError> {
        let ScrubOp::RuntimeScrub { symbol, at, guards } = op else { return Ok(true) };
        let target = match (rt_named_helper(symbol), at.as_slice(), self.place_ref(place)?) {
            (Some(helper), [0], PlaceRef::Local { idx, .. }) if guards.is_empty() => {
                self.code.local_get(idx);
                helper
            }
            (Some(helper), &[off], PlaceRef::Mem { loc, .. }) if guards.is_empty() => {
                let off = self.push_loc_base(&loc, off);
                self.code.wasm_load_mem(ValType::I64, 8, off);
                helper
            }
            _ => return Ok(false),
        };
        self.code.call_internal(target);
        self.code.drop_();
        Ok(true)
    }

    // @sace-calls heap_mark_one
    /// Marks the secret `String` / `Bytes` buffers `place` holds right after a `let` / assignment
    /// binds it (the same mark its scrub `Drop` sets), so a trap before that `Drop` still finds
    /// them for `$trap_wipe`'s heap scrub. Ops the mark cannot reach are left to the `Drop`.
    pub(crate) fn heap_mark_secrets(&mut self, place: &MirPlace) -> Result<(), WasmError> {
        if self.mir.scrubs.fns.is_empty() && self.mir.scrubs.fields.is_empty() {
            return Ok(());
        }
        let Some(plan) = sal_mir::mir::secret_scrub::drop_scrub(self.mir, &self.f.name, place) else { return Ok(()) };
        for op in &plan.ops {
            self.heap_mark_one(place, op)?;
        }
        Ok(())
    }
}
