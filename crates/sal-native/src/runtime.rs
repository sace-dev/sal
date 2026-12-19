//! Zero-GC, deterministic handle-based C-ABI runtime for Cranelift JIT and AOT SAL binaries.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::Write;
use std::sync::atomic::{AtomicI64, Ordering};
use words::WordsState;

mod bytes;
mod collections;
mod cow;
mod decimal;
mod direct;
mod direct_abi;
mod ordered;
mod own;
mod pool;
mod secret;
mod secret_abi;
mod tomb;
mod words;
mod words_ffi;
mod words_keyed;
mod words_pool;

pub use bytes::{
    sal_rt_bytes_append, sal_rt_bytes_data, sal_rt_bytes_drop, sal_rt_bytes_from_slice,
    sal_rt_bytes_from_str, sal_rt_bytes_get, sal_rt_bytes_len, sal_rt_bytes_new, sal_rt_bytes_push,
    sal_rt_bytes_set, sal_rt_bytes_slice, sal_rt_bytes_to_str, sal_rt_str_from_utf8_owned,
};
pub use collections::{
    sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_get, sal_rt_list_len, sal_rt_list_new,
    sal_rt_list_push, sal_rt_list_rc, sal_rt_list_set, sal_rt_live_allocations, sal_rt_map_clone,
    sal_rt_map_drop, sal_rt_map_get, sal_rt_map_has, sal_rt_map_key_at, sal_rt_map_len,
    sal_rt_map_new, sal_rt_map_rc, sal_rt_map_remove, sal_rt_map_set, sal_rt_map_val_at,
    sal_rt_handle_release, sal_rt_live_strings, sal_rt_str_clone,
};
pub use decimal::{
    live_decimal_bytes_allocations, sal_rt_dec_add, sal_rt_dec_cmp,
    sal_rt_dec_drop, sal_rt_dec_eq, sal_rt_dec_from_f64, sal_rt_dec_hash, sal_rt_dec_from_int,
    sal_rt_dec_from_scaled, sal_rt_dec_from_str, sal_rt_dec_from_u64, sal_rt_dec_keep,
    sal_rt_dec_lt, sal_rt_dec_mantissa, sal_rt_dec_mark, sal_rt_dec_mul, sal_rt_dec_neg,
    sal_rt_dec_release_from, sal_rt_dec_scale, sal_rt_dec_sub, sal_rt_dec_to_f64,
    sal_rt_dec_to_int, sal_rt_dec_to_u64, sal_rt_has_arith_error, sal_rt_set_arith_error,
    sal_rt_take_arith_error,
};
pub use direct_abi::{
    sal_rt_list_drop_direct, sal_rt_list_push_unique, sal_rt_list_set_unique, sal_rt_map_drop_direct,
    sal_rt_map_remove_unique, sal_rt_map_set_unique, sal_rt_queue_drop_direct, sal_rt_queue_pop_unique,
    sal_rt_queue_push_unique, sal_rt_set_drop_direct, sal_rt_set_insert_unique, sal_rt_set_remove_unique,
};
pub use ordered::{
    sal_rt_queue_clone, sal_rt_queue_drop, sal_rt_queue_len, sal_rt_queue_new, sal_rt_queue_peek,
    sal_rt_queue_pop, sal_rt_queue_push, sal_rt_queue_rc, sal_rt_set_clone, sal_rt_set_contains,
    sal_rt_set_drop, sal_rt_set_get_at, sal_rt_set_insert, sal_rt_set_len, sal_rt_set_new,
    sal_rt_set_rc, sal_rt_set_remove,
};
pub use own::{
    sal_rt_hash_init, sal_rt_hash_mix, sal_rt_own_clone, sal_rt_own_drop, sal_rt_own_get_word, sal_rt_own_make_unique,
    sal_rt_own_mark_child, sal_rt_own_new, sal_rt_own_same, sal_rt_own_set_word, sal_rt_own_take_child,
};
pub use pool::{
    sal_rt_pool_alloc, sal_rt_pool_capacity, sal_rt_pool_drop, sal_rt_pool_free, sal_rt_pool_get,
    sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_new, sal_rt_pool_new_bounded,
    sal_rt_pool_new_bounded_words, sal_rt_pool_set,
};
pub use secret_abi::{sal_rt_own_scrub, sal_rt_secret_scrub_bytes, sal_rt_secret_scrub_str};
pub use trap_site::{sal_rt_set_trap_site, take_trap_info};
pub use words_ffi::{
    sal_rt_words_clone, sal_rt_words_drop, sal_rt_words_rc, sal_rt_words_len,
    sal_rt_list_new_words, sal_rt_list_push_words, sal_rt_list_get_words, sal_rt_list_set_words,
    sal_rt_map_new_words, sal_rt_map_set_words, sal_rt_map_get_words, sal_rt_map_has_words,
    sal_rt_map_remove_words, sal_rt_map_key_at_words, sal_rt_map_val_at_words,
    sal_rt_set_new_words, sal_rt_set_insert_words, sal_rt_set_contains_words,
    sal_rt_set_remove_words, sal_rt_set_get_at_words, sal_rt_queue_new_words,
    sal_rt_queue_push_words, sal_rt_queue_pop_words, sal_rt_queue_peek_words,
    sal_rt_pool_new_words, sal_rt_pool_alloc_words, sal_rt_pool_get_words, sal_rt_pool_set_words,
    sal_rt_pool_free_words, sal_rt_pool_is_live_words, sal_rt_pool_capacity_words,
};

use cow::{CowTable, cow_clear, cow_new};
use ordered::{OrderedMap, OrderedSet};
use own::OwnBox;
use pool::GenPool;
use sal_core::numeric::Decimal128;
use sal_mir::trap::TrapCode;

pub(crate) struct RuntimeState {
    pub(crate) next_handle: i64,
    pub(crate) strings: BTreeMap<i64, Vec<u8>>,
    /// Interned literal bytes -> their immortal `strings` handle (`sal_rt_str_from_utf8`).
    pub(crate) literals: BTreeMap<Vec<u8>, i64>,
    pub(crate) lists: CowTable<Vec<i64>>,
    pub(crate) pools: BTreeMap<i64, GenPool>,
    pub(crate) maps: CowTable<OrderedMap>,
    pub(crate) sets: CowTable<OrderedSet>,
    pub(crate) queues: CowTable<VecDeque<i64>>,
    pub(crate) owns: CowTable<OwnBox>,
    pub(crate) decimals: BTreeMap<i64, Decimal128>,
    pub(crate) bytes: BTreeMap<i64, Vec<u8>>,
    pub(crate) words: WordsState,
    /// `String` / `Bytes` handles marked by `sal_rt_secret_scrub_*` (zeroed at final release).
    pub(crate) secret: BTreeSet<i64>,
}

thread_local! {
    /// Per-thread runtime state. SAL handles are thread-affine (`SAL_1_1_4_OWNERSHIP.md` §1), so
    /// no lock sits on any `sal_rt_*` path and threads never contend. `next_handle == 0` until
    /// the thread's first runtime call assigns its tag ([`thread_handle_base`]).
    static RUNTIME: RefCell<RuntimeState> = const {
        RefCell::new(RuntimeState {
            next_handle: 0,
            strings: BTreeMap::new(),
            literals: BTreeMap::new(),
            lists: cow_new(),
            pools: BTreeMap::new(),
            maps: cow_new(),
            sets: cow_new(),
            queues: cow_new(),
            owns: cow_new(),
            decimals: BTreeMap::new(),
            bytes: BTreeMap::new(),
            words: WordsState::new(),
            secret: BTreeSet::new(),
        })
    };
}

/// Handle bits below a thread's tag: each thread mints handles `tag << 40 | 1..2^40`, so a
/// handle minted on one thread is never live in another thread's tables (P0-17b).
const HANDLE_TAG_SHIFT: u32 = 40;

/// The next unused thread tag (`1..2^23`, so every handle stays positive).
static NEXT_THREAD_TAG: AtomicI64 = AtomicI64::new(1);

/// First handle of a new thread: a fresh tag above [`HANDLE_TAG_SHIFT`], or `i64::MAX` (every
/// allocation fails with `0`) once the tags are exhausted, which never aliases another thread.
fn thread_handle_base() -> i64 {
    let tag = NEXT_THREAD_TAG.fetch_add(1, Ordering::Relaxed);
    if (1..1 << (63 - HANDLE_TAG_SHIFT)).contains(&tag) { (tag << HANDLE_TAG_SHIFT) | 1 } else { i64::MAX }
}

// @sace-calls thread_handle_base
/// Tag this thread's handle space on first use; a counter that ran out of its 40 bits stops at
/// `i64::MAX` instead of spilling into the next thread's tag.
fn ensure_handle_space(st: &mut RuntimeState) {
    if st.next_handle == 0 {
        st.next_handle = thread_handle_base();
    } else if st.next_handle & ((1 << HANDLE_TAG_SHIFT) - 1) == 0 {
        st.next_handle = i64::MAX;
    }
}

// @sace-calls ensure_handle_space
/// Run `f` on this thread's runtime state. Re-entrant use or access during thread teardown
/// never panics: it sets the sticky runtime trap and returns `R::default()` (fail closed).
pub(crate) fn with_state<R: Default>(f: impl FnOnce(&mut RuntimeState) -> R) -> R {
    let ran = RUNTIME.try_with(|cell| {
        cell.try_borrow_mut().ok().map(|mut st| {
            ensure_handle_space(&mut st);
            f(&mut st)
        })
    });
    ran.ok().flatten().unwrap_or_else(|| {
        decimal::set_arith_error_flag();
        R::default()
    })
}

pub(crate) fn alloc_handle(st: &mut RuntimeState) -> Option<i64> {
    let id = st.next_handle;
    let next = id.checked_add(1)?;
    st.next_handle = next;
    Some(id)
}

fn insert_string(st: &mut RuntimeState, bytes: Vec<u8>) -> i64 {
    let Some(id) = alloc_handle(st) else {
        return 0;
    };
    st.strings.insert(id, bytes);
    id
}

thread_local! {
    /// `TRAP_*` code of the first JIT trap since the last [`take_trap`] (`0`: none recorded).
    static LAST_TRAP_CODE: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

// @sace-calls trap_with
/// Record a JIT trap: keep the first `TRAP_*` `code` (preserving `u8::MAX` for law-budget bail;
/// any other unknown code is [`TrapCode::Overflow`]) and set the sticky error flag (returns `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_trap(code: i64) -> i64 {
    let raw = u8::try_from(code).ok();
    let (stored, trap) = if raw == Some(u8::MAX) {
        (u8::MAX, TrapCode::Overflow)
    } else {
        let t = raw.and_then(TrapCode::from_u8).unwrap_or(TrapCode::Overflow);
        (t.code(), t)
    };
    let _ = LAST_TRAP_CODE.try_with(|last| {
        if last.get() == 0 {
            last.set(stored);
        }
    });
    decimal::trap_with(trap)
}

// @sace-calls from_u8
// @sace-calls take_site
/// Take (and clear) the pending trap of this thread: `Some(TRAP_*)` if the sticky error flag
/// was set. A JIT trap reports its own code; a runtime builtin error reports the exact
/// [`TrapCode`] it recorded (`Bounds` for an index, `Cast` for a conversion, else `Overflow`).
/// Its site id is cleared too ([`take_trap_info`] reads it first).
pub fn take_trap() -> Option<u8> {
    let _ = trap_site::take_site();
    let code = LAST_TRAP_CODE.try_with(|last| last.replace(0)).unwrap_or(0);
    let pending = sal_rt_take_arith_error();
    let builtin = u8::try_from(pending).ok().and_then(TrapCode::from_u8).unwrap_or(TrapCode::Overflow);
    (pending != 0).then_some(if code == 0 { builtin.code() } else { code })
}

// @sace-calls clear
// @sace-calls take_trap
// @sace-calls reclaim
/// Reset this thread's handle tables and restart its handle IDs at `1` above its thread tag
/// (deterministic test isolation; other threads' state is untouched).
pub fn reset_runtime_state() {
    let _ = take_trap();
    let _ = sal_rt_dec_release_from(0, -1);
    with_state(|st| {
        secret::reclaim(st);
        if st.next_handle != i64::MAX {
            st.next_handle = (st.next_handle & !((1 << HANDLE_TAG_SHIFT) - 1)) | 1;
        }
        st.strings.clear();
        st.literals.clear();
        cow_clear(&mut st.lists);
        st.pools.clear();
        cow_clear(&mut st.maps);
        cow_clear(&mut st.sets);
        cow_clear(&mut st.queues);
        cow_clear(&mut st.owns);
        st.decimals.clear();
        st.bytes.clear();
        st.words.clear();
    });
}

/// The interned handle of literal `bytes`: one immortal `strings` entry per distinct content, so
/// evaluating a literal in a loop allocates once (P1-08). Strings are immutable, and a compiler
/// release (`sal_rt_handle_release`) never frees an interned handle.
fn intern_literal(st: &mut RuntimeState, bytes: &[u8]) -> i64 {
    if let Some(&id) = st.literals.get(bytes)
        && st.strings.contains_key(&id)
    {
        return id;
    }
    let id = insert_string(st, bytes.to_vec());
    if id != 0 {
        st.literals.insert(bytes.to_vec(), id);
    }
    id
}

// @sace-calls ffi_byte_slice
// @sace-calls intern_literal
/// Intern a UTF-8/byte string literal from a raw pointer and byte length (see [`intern_literal`]).
///
/// Returns a positive handle ID on success, or `0` on negative length or null non-empty pointer.
///
/// # Safety
/// If `len > 0`, `ptr` must point to at least `len` readable bytes for the duration of this call.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn sal_rt_str_from_utf8(ptr: *const u8, len: i64) -> i64 {
    // SAFETY: Caller's contract matches `bytes::ffi_byte_slice`.
    let Some(bytes) = (unsafe { bytes::ffi_byte_slice(ptr, len) }) else {
        return 0;
    };
    with_state(|st| intern_literal(st, bytes))
}

/// Return the byte length of a string handle (`0` if `handle` is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_len(handle: i64) -> i64 {
    with_state(|st| {
        st.strings
            .get(&handle)
            .map_or(0, |bytes| i64::try_from(bytes.len()).unwrap_or(i64::MAX))
    })
}

// @sace-calls buf_data_addr
/// Address of the first byte of a string handle (`0` if `handle` is invalid). The bytes are
/// immutable and stay put while the handle is live, so a foreign `extern` (SAL 1.1.4 D3) may
/// read a `StrSlice` view through this pointer for the duration of its call. An empty string
/// gets a real static byte, not the dangling non-null pointer of an empty buffer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_data(handle: i64) -> i64 {
    with_state(|st| st.strings.get(&handle).map_or(0, |buf| bytes::buf_data_addr(buf)))
}

// @sace-calls trap_with
/// Return byte `0..=255` at `idx` in a string handle, trapping (sticky error + `-1`) if `handle`
/// is invalid (`TrapCode::Overflow`) or `idx` is out of bounds (`TrapCode::Bounds`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_byte_at(handle: i64, idx: i64) -> i64 {
    with_state(|st| {
        let Some(bytes) = st.strings.get(&handle) else {
            decimal::set_arith_error_flag();
            return -1;
        };
        let byte = usize::try_from(idx).ok().and_then(|i| bytes.get(i));
        byte.map_or_else(|| decimal::trap_with(TrapCode::Bounds) - 1, |&b| i64::from(b))
    })
}

// @sace-calls trap_with
/// Slice UTF-8 bytes `[start, end)` from a string handle, returning a new handle.
///
/// Traps (sets sticky runtime error and returns `0` without allocating a handle)
/// when `handle` is invalid (`TrapCode::Overflow`), or (`TrapCode::Bounds`) when `start < 0`,
/// `end < 0`, `start > end`, `end > len`, either endpoint falls inside a multi-byte UTF-8
/// codepoint, or the source handle is not valid UTF-8.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_slice(handle: i64, start: i64, end: i64) -> i64 {
    with_state(|st| {
        let Some(bytes) = st.strings.get(&handle) else {
            decimal::set_arith_error_flag();
            return 0;
        };
        let len = bytes.len();
        let valid = usize::try_from(start)
            .ok()
            .zip(usize::try_from(end).ok())
            .filter(|&(s, e)| s <= e && e <= len)
            .and_then(|(s, e)| {
                std::str::from_utf8(bytes)
                    .ok()
                    .and_then(|text| text.get(s..e))
                    .map(|sub| sub.as_bytes().to_vec())
            });
        if let Some(sliced) = valid {
            return insert_string(st, sliced);
        }
        decimal::trap_with(TrapCode::Bounds)
    })
}

/// Concatenate two string handles into a newly allocated string handle (`0` if either is invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_concat(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let (Some(ba), Some(bb)) = (st.strings.get(&a), st.strings.get(&b)) else {
            return 0;
        };
        let mut combined = Vec::with_capacity(ba.len().saturating_add(bb.len()));
        combined.extend_from_slice(ba);
        combined.extend_from_slice(bb);
        insert_string(st, combined)
    })
}

/// Compare two string handles for byte equality (`1` if equal, `0` if unequal or invalid).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_str_eq(a: i64, b: i64) -> i64 {
    with_state(|st| {
        let equal = match (st.strings.get(&a), st.strings.get(&b)) {
            (Some(ba), Some(bb)) => ba == bb,
            _ => false,
        };
        i64::from(equal)
    })
}

/// Print an `i64` followed by a newline to stdout, returning `0` on success or `-1` on I/O error.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_io_print_i64(val: i64) -> i64 {
    if writeln!(std::io::stdout(), "{val}").is_ok() {
        0
    } else {
        -1
    }
}

/// Print a managed string handle followed by a newline to stdout (`0` on success, `-1` on error).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_io_print_str(handle: i64) -> i64 {
    let bytes = with_state(|st| st.strings.get(&handle).cloned());
    let Some(bytes) = bytes else {
        return -1;
    };
    let text = String::from_utf8_lossy(&bytes);
    if writeln!(std::io::stdout(), "{text}").is_ok() {
        0
    } else {
        -1
    }
}

/// `(stringify!(f), f as *const u8)` for each runtime export `f`: a name can never drift from
/// its function pointer.
macro_rules! rt_table {
    ($($f:ident),* $(,)?) => { vec![$((stringify!($f), $f as *const u8)),*] };
}

/// `(symbol_name, fn_ptr)` of every `sal_rt_*` export for registering in `JITBuilder`, in
/// [`sal_mir::rt_manifest::RT_MANIFEST`] order (`runtime_rt` checks the two match 1-to-1).
pub fn runtime_symbols() -> Vec<(&'static str, *const u8)> {
    rt_table![
        sal_rt_str_from_utf8, sal_rt_str_len, sal_rt_str_byte_at, sal_rt_str_slice, sal_rt_str_concat,
        sal_rt_str_eq, sal_rt_hash_init, sal_rt_hash_mix, sal_rt_live_allocations, sal_rt_io_print_i64,
        sal_rt_io_print_str, sal_rt_has_arith_error, sal_rt_set_arith_error, sal_rt_set_trap,
        sal_rt_take_arith_error, sal_rt_handle_release, sal_rt_live_strings, sal_rt_str_clone, sal_rt_list_new, sal_rt_list_clone, sal_rt_list_drop, sal_rt_list_rc,
        sal_rt_list_push, sal_rt_list_len, sal_rt_list_get, sal_rt_list_set, sal_rt_map_new, sal_rt_map_clone,
        sal_rt_map_drop, sal_rt_map_rc, sal_rt_map_set, sal_rt_map_get, sal_rt_map_has, sal_rt_map_len,
        sal_rt_map_remove, sal_rt_map_key_at, sal_rt_map_val_at, sal_rt_set_new, sal_rt_set_clone,
        sal_rt_set_drop, sal_rt_set_rc, sal_rt_set_insert, sal_rt_set_contains, sal_rt_set_remove,
        sal_rt_set_len, sal_rt_set_get_at, sal_rt_queue_new, sal_rt_queue_clone, sal_rt_queue_drop,
        sal_rt_queue_rc, sal_rt_queue_push, sal_rt_queue_pop, sal_rt_queue_peek, sal_rt_queue_len,
        sal_rt_pool_new, sal_rt_pool_new_bounded, sal_rt_pool_drop, sal_rt_pool_alloc, sal_rt_pool_get,
        sal_rt_pool_set, sal_rt_pool_free, sal_rt_pool_is_live, sal_rt_pool_len, sal_rt_pool_capacity,
        sal_rt_own_new, sal_rt_own_mark_child, sal_rt_own_get_word, sal_rt_own_set_word, sal_rt_own_take_child,
        sal_rt_own_clone, sal_rt_own_drop, sal_rt_own_make_unique, sal_rt_own_same, sal_rt_dec_from_int, sal_rt_dec_from_u64, sal_rt_dec_from_scaled,
        sal_rt_dec_from_str, sal_rt_dec_from_f64, sal_rt_dec_add, sal_rt_dec_sub, sal_rt_dec_mul,
        sal_rt_dec_neg, sal_rt_dec_eq, sal_rt_dec_lt, sal_rt_dec_cmp, sal_rt_dec_hash, sal_rt_dec_mantissa,
        sal_rt_dec_scale, sal_rt_dec_to_int, sal_rt_dec_to_u64, sal_rt_dec_to_f64, sal_rt_dec_drop,
        sal_rt_dec_mark, sal_rt_dec_keep, sal_rt_dec_release_from, sal_rt_bytes_new, sal_rt_bytes_drop,
        sal_rt_bytes_len, sal_rt_bytes_push, sal_rt_bytes_get, sal_rt_bytes_set, sal_rt_bytes_from_str, sal_rt_bytes_to_str, sal_rt_bytes_slice, sal_rt_bytes_append, sal_rt_list_push_unique,
        sal_rt_list_set_unique, sal_rt_map_set_unique, sal_rt_map_remove_unique, sal_rt_set_insert_unique,
        sal_rt_set_remove_unique, sal_rt_queue_push_unique, sal_rt_queue_pop_unique, sal_rt_list_drop_direct,
        sal_rt_map_drop_direct, sal_rt_set_drop_direct, sal_rt_queue_drop_direct, sal_rt_words_clone,
        sal_rt_words_drop, sal_rt_words_rc, sal_rt_words_len, sal_rt_list_new_words, sal_rt_list_push_words,
        sal_rt_list_get_words, sal_rt_list_set_words, sal_rt_map_new_words, sal_rt_map_set_words,
        sal_rt_map_get_words, sal_rt_map_has_words, sal_rt_map_remove_words, sal_rt_map_key_at_words,
        sal_rt_map_val_at_words, sal_rt_set_new_words, sal_rt_set_insert_words, sal_rt_set_contains_words,
        sal_rt_set_remove_words, sal_rt_set_get_at_words, sal_rt_queue_new_words, sal_rt_queue_push_words,
        sal_rt_queue_pop_words, sal_rt_queue_peek_words, sal_rt_pool_new_words, sal_rt_pool_alloc_words,
        sal_rt_pool_get_words, sal_rt_pool_set_words, sal_rt_pool_free_words, sal_rt_pool_is_live_words,
        sal_rt_pool_capacity_words, sal_rt_pool_new_bounded_words, sal_rt_secret_scrub_str, sal_rt_secret_scrub_bytes, sal_rt_own_scrub,
        sal_rt_str_data, sal_rt_bytes_data, sal_rt_bytes_from_slice, sal_rt_str_from_utf8_owned,
    ]
}

mod trap_site;
