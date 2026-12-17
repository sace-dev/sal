//! Lowering-facing `sal_rt_map_*` / `sal_rt_set_*` entrypoints (named exactly after their
//! `RT_MANIFEST` symbol, so `heap::rt_heap_helper` routes lowered `Map` / `Set` builtins here),
//! including the direct-ownership twins (`*_unique`, `*_drop_direct`).
//!
//! Each one forwards to the sticky-ABI helper of `heap_map.rs` and then traps in place when that
//! recorded a runtime error, where the JIT sets the sticky flag and traps on return (the flag is
//! cleared first, so a host that catches the trap can keep using the instance). A direct twin
//! traps unless its handle is live with an unshared buffer (`rc == 1`), as `runtime::direct`
//! does, then runs the copy-on-write op (which cannot split).

use super::heap_map::{
    RT_MAP_CLONE, RT_MAP_DROP, RT_MAP_GET, RT_MAP_HAS, RT_MAP_KEY_AT, RT_MAP_LEN, RT_MAP_NEW, RT_MAP_RC, RT_MAP_REMOVE, RT_MAP_SET,
    RT_MAP_VAL_AT, RT_SET_CLONE, RT_SET_CONTAINS, RT_SET_DROP, RT_SET_GET_AT, RT_SET_INSERT, RT_SET_LEN, RT_SET_NEW, RT_SET_RC,
    RT_SET_REMOVE,
};
use super::heap_map_core::{I32, I64, KC_LOOKUP, M_MAP, M_SET, hdr};
use super::{HeapEnv, HeapHelperSpec, STICKY_TRAP, slot};
use crate::wasm::checked::trap_if_top;
use crate::wasm::encode::{CodeBuf, ValType};

/// `(lowered symbol, sticky-ABI helper, i64 params, unique-check tag mask or 0)`.
const RT_FORWARDS: [(&str, &str, u32, i32); 26] = [
    ("sal_rt_map_new", RT_MAP_NEW, 0, 0),
    ("sal_rt_map_clone", RT_MAP_CLONE, 1, 0),
    ("sal_rt_map_drop", RT_MAP_DROP, 1, 0),
    ("sal_rt_map_rc", RT_MAP_RC, 1, 0),
    ("sal_rt_map_set", RT_MAP_SET, 3, 0),
    ("sal_rt_map_get", RT_MAP_GET, 2, 0),
    ("sal_rt_map_has", RT_MAP_HAS, 2, 0),
    ("sal_rt_map_len", RT_MAP_LEN, 1, 0),
    ("sal_rt_map_remove", RT_MAP_REMOVE, 2, 0),
    ("sal_rt_map_key_at", RT_MAP_KEY_AT, 2, 0),
    ("sal_rt_map_val_at", RT_MAP_VAL_AT, 2, 0),
    ("sal_rt_set_new", RT_SET_NEW, 0, 0),
    ("sal_rt_set_clone", RT_SET_CLONE, 1, 0),
    ("sal_rt_set_drop", RT_SET_DROP, 1, 0),
    ("sal_rt_set_rc", RT_SET_RC, 1, 0),
    ("sal_rt_set_insert", RT_SET_INSERT, 2, 0),
    ("sal_rt_set_contains", RT_SET_CONTAINS, 2, 0),
    ("sal_rt_set_remove", RT_SET_REMOVE, 2, 0),
    ("sal_rt_set_len", RT_SET_LEN, 1, 0),
    ("sal_rt_set_get_at", RT_SET_GET_AT, 2, 0),
    ("sal_rt_map_set_unique", RT_MAP_SET, 3, M_MAP),
    ("sal_rt_map_remove_unique", RT_MAP_REMOVE, 2, M_MAP),
    ("sal_rt_set_insert_unique", RT_SET_INSERT, 2, M_SET),
    ("sal_rt_set_remove_unique", RT_SET_REMOVE, 2, M_SET),
    ("sal_rt_map_drop_direct", RT_MAP_DROP, 1, M_MAP),
    ("sal_rt_set_drop_direct", RT_SET_DROP, 1, M_SET),
];

/// Locals after the params: `r: i64`, `flag: i32`.
const LOCALS: &[(u32, ValType)] = &[(1, I64), (1, I32)];

/// One spec per [`RT_FORWARDS`] row.
macro_rules! forward_specs {
    ($($i:literal),*) => {
        [$(HeapHelperSpec {
            name: RT_FORWARDS[$i].0,
            params: PARAMS[RT_FORWARDS[$i].2 as usize],
            results: &[I64],
            locals: LOCALS,
            build: forward_body::<$i>,
        }),*]
    };
}

/// `i64` parameter lists by arity.
const PARAMS: [&[ValType]; 4] = [&[], &[I64], &[I64; 2], &[I64; 3]];

// @sace-calls forward_body
/// The lowering-facing keyed family.
pub(crate) const MAP_RT_HELPERS: &[HeapHelperSpec] =
    &forward_specs!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25);

// @sace-calls trap_if_top
// @sace-calls exit
/// Pushes `1` when the pending sticky trap is set and clears it, then traps on it.
pub(crate) fn trap_on_sticky(c: &mut CodeBuf, env: &HeapEnv) {
    c.global_get(STICKY_TRAP);
    c.op(0x50);
    c.op(0x45);
    c.i64_const(0);
    c.global_set(STICKY_TRAP);
    trap_if_top(c, env.exit());
}

// @sace-calls trap_on_sticky
// @sace-calls trap_if_top
// @sace-calls exit
/// Row `ROW` of [`RT_FORWARDS`] (params `0..n`; locals `n` = `r`, `n + 1` = `flag`).
fn forward_body<const ROW: usize>(c: &mut CodeBuf, env: &HeapEnv) {
    let (_, target, n, unique) = RT_FORWARDS[ROW];
    if unique != 0 {
        // Direct ownership: the handle must be live and its buffer unshared.
        c.local_get(0);
        c.i32_const(unique);
        c.i64_const(0);
        c.call_internal(KC_LOOKUP);
        c.local_set(n + 1);
        c.local_get(n + 1);
        c.op(0x45);
        trap_if_top(c, env.exit());
        c.local_get(n + 1);
        c.load_val(I32, slot::PTR);
        c.load_val(I32, hdr::RC);
        c.i32_const(1);
        c.op(0x47);
        trap_if_top(c, env.exit());
    }
    for p in 0..n {
        c.local_get(p);
    }
    c.call_internal(target);
    c.local_set(n);
    trap_on_sticky(c, env);
    c.local_get(n);
}

#[cfg(test)]
mod tests {
    use super::RT_FORWARDS;

    /// Every lowered row names a real `RT_MANIFEST` symbol of matching arity.
    #[test]
    fn forwards_match_the_manifest() {
        for (sym, _, n, _) in RT_FORWARDS {
            let spec = sal_mir::rt_manifest::rt_symbol(sym);
            assert_eq!(spec.map(|s| s.params.len()), Some(n as usize), "{sym}");
        }
    }
}
