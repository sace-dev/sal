//! C-ABI exports of the `Secret<T>` scrub entrypoints (SAL 1.1.4 §1.7). This module holds only
//! the `#[unsafe(no_mangle)]` export attributes; every operation is implemented in
//! `forbid(unsafe_code)` `secret.rs`. Invalid and zero handles are a no-op.

use super::secret;

// @sace-calls scrub_str
/// `Secret<String>` drop: mark string `handle` secret; it is zeroed when it is reclaimed.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_secret_scrub_str(handle: i64) {
    secret::scrub_str(handle);
}

// @sace-calls scrub_bytes
/// `Secret<Bytes>` drop: mark byte buffer `handle` secret; `sal_rt_bytes_drop` zeroes it.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_secret_scrub_bytes(handle: i64) {
    secret::scrub_bytes(handle);
}

// @sace-calls scrub_own
/// `Secret` payload of an `Own` box: mark it; every word is zeroed when its last alias frees it
/// (or at reclamation). Live aliases, including ones reaching it through a shared parent box,
/// keep reading it until then.
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_own_scrub(handle: i64) {
    secret::scrub_own(handle);
}

#[cfg(test)]
mod tests {
    use super::{sal_rt_own_scrub, sal_rt_secret_scrub_bytes, sal_rt_secret_scrub_str};
    use crate::runtime::collections::sal_rt_live_allocations;
    use crate::runtime::bytes::{sal_rt_bytes_drop, sal_rt_bytes_get, sal_rt_bytes_new, sal_rt_bytes_push};
    use crate::runtime::{insert_string, reset_runtime_state, runtime_symbols, secret, with_state};
    use std::collections::BTreeSet;

    // @sace-calls sal_rt_secret_scrub_bytes
    /// The export only marks the buffer: a live alias still reads the secret until the final
    /// `sal_rt_bytes_drop`, which consumes the mark.
    #[test]
    fn scrub_bytes_export_defers_zeroing_to_the_final_release() {
        reset_runtime_state();
        let h = sal_rt_bytes_new();
        sal_rt_bytes_push(h, 0x53);
        sal_rt_bytes_push(h, 0x45);
        sal_rt_secret_scrub_bytes(h);
        assert_eq!(sal_rt_bytes_get(h, 1), 0x45, "a live alias is not corrupted");
        assert!(with_state(|st| st.secret.contains(&h)));
        assert_eq!(sal_rt_bytes_drop(h), 1);
        assert!(with_state(|st| st.secret.is_empty()), "the final release consumes the mark");
    }

    // @sace-calls insert_string
    // @sace-calls sal_rt_secret_scrub_str
    // @sace-calls reclaim
    #[test]
    fn scrub_str_export_leaves_aliases_intact_and_reclamation_zeroes_it() {
        reset_runtime_state();
        let h = with_state(|st| insert_string(st, b"api-key".to_vec()));
        sal_rt_secret_scrub_str(h);
        assert_eq!(with_state(|st| st.strings.get(&h).cloned()), Some(b"api-key".to_vec()));
        with_state(secret::reclaim);
        assert_eq!(with_state(|st| st.strings.get(&h).cloned()), Some(vec![0; 7]));
    }

    // @sace-calls sal_rt_own_scrub
    // @sace-calls runtime_symbols
    #[test]
    fn exports_ignore_invalid_handles_and_register_unique_symbols() {
        reset_runtime_state();
        let live = sal_rt_live_allocations();
        for h in [0, -1, 4242] {
            sal_rt_secret_scrub_str(h);
            sal_rt_secret_scrub_bytes(h);
            sal_rt_own_scrub(h);
        }
        assert!(with_state(|st| st.secret.is_empty()));
        assert_eq!(sal_rt_live_allocations(), live);
        let exports = ["sal_rt_secret_scrub_str", "sal_rt_secret_scrub_bytes", "sal_rt_own_scrub"];
        let symbols: Vec<_> = runtime_symbols().into_iter().filter(|(name, _)| exports.contains(name)).collect();
        let names: BTreeSet<&str> = symbols.iter().map(|(name, _)| *name).collect();
        assert_eq!((names.len(), symbols.len()), (3, 3));
        assert!(symbols.iter().all(|(_, ptr)| !ptr.is_null()));
    }
}
