#![forbid(unsafe_code)]
//! `Secret<T>` scrubbing in the runtime (SAL 1.1.4 §1.7; `CryptoSecret.lean`'s
//! `secret_scrubbed_on_drop` / `secret_scrubbed_on_reclaim`). The `sal_rt_secret_scrub_str`,
//! `sal_rt_secret_scrub_bytes` and `sal_rt_own_scrub` exports (in `secret_abi.rs`, since
//! `#[no_mangle]` is itself `unsafe_code`) set a sticky secret bit on the buffer behind a handle,
//! and the buffer's *last* owner zeroes it:
//!
//! * `Own` boxes are copy-on-write and reference counted: `sal_rt_own_scrub` only marks the box,
//!   whatever its `rc` (an `rc == 1` inner box may still be read through a shared parent).
//!   Freeing a marked box (its last `rc == 0` release) zeroes every word, reclamation zeroes
//!   every marked box still live, and a `make_unique` path copy of a marked box stays marked.
//! * `String` / `Bytes` handles are copied freely and carry no reference count, so zeroing at a
//!   scrub could corrupt a live alias. The bit defers it to the final release, which zeroes the
//!   bytes right before freeing them: `sal_rt_bytes_drop`, or the compiler's scope-exit
//!   `sal_rt_handle_release` once the last local sharing a dynamic `Secret<String>` dies (V2 App
//!   3 P1-B6; interned literals are never freed), else reclamation (`reset_runtime_state`).
//!
//! Zeroing is `fill(0)` followed by [`std::hint::black_box`] on the buffer, in safe Rust: the
//! opaque use of the zeroed slice keeps the stores observable, so they are not removed as dead
//! stores before the free. Invalid or zero handles are a no-op; live-allocation counts never
//! change.

use super::own::{scrub_box, zero_secret_boxes};
use super::{RuntimeState, with_state};
use std::collections::{BTreeMap, BTreeSet};

// @sace-calls mark
/// `sal_rt_secret_scrub_str`: mark string `h` secret (zeroed at its final release or reclamation).
pub(super) fn scrub_str(h: i64) {
    with_state(|st| mark(&st.strings, &mut st.secret, h));
}

// @sace-calls mark
/// `sal_rt_secret_scrub_bytes`: mark byte buffer `h` secret (zeroed by `sal_rt_bytes_drop`).
pub(super) fn scrub_bytes(h: i64) {
    with_state(|st| mark(&st.bytes, &mut st.secret, h));
}

// @sace-calls scrub_box
/// `sal_rt_own_scrub`: mark box `h` secret; the whole box is zeroed when its last alias frees it
/// (or at reclamation), never at the scrub itself.
pub(super) fn scrub_own(h: i64) {
    with_state(|st| scrub_box(&mut st.owns, h));
}

// @sace-calls zero_marked
// @sace-calls zero_secret_boxes
/// Reclamation (`reset_runtime_state`): zero every marked buffer before the tables are cleared.
pub(super) fn reclaim(st: &mut RuntimeState) {
    zero_marked(&mut st.strings, &mut st.bytes, &mut st.secret);
    zero_secret_boxes(&mut st.owns);
}

/// Overwrite every byte of `buf` with zero; the stores stay observable (see the module docs).
pub(super) fn zero_bytes(buf: &mut [u8]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

/// Overwrite every word of `buf` with zero; the stores stay observable (see the module docs).
pub(super) fn zero_words(buf: &mut [i64]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

/// `sal_rt_secret_scrub_str` / `_bytes`: mark buffer `h` of `table` secret (a no-op for an
/// invalid handle). Aliases may still be live, so it is zeroed at its final release.
pub(super) fn mark(table: &BTreeMap<i64, Vec<u8>>, secret: &mut BTreeSet<i64>, h: i64) {
    if table.contains_key(&h) {
        secret.insert(h);
    }
}

// @sace-calls zero_bytes
/// Final release of byte buffer `h`: remove it, zeroed first when it is marked secret.
pub(super) fn release_bytes(table: &mut BTreeMap<i64, Vec<u8>>, secret: &mut BTreeSet<i64>, h: i64) -> Option<Vec<u8>> {
    let mut buf = table.remove(&h)?;
    if secret.remove(&h) {
        zero_bytes(&mut buf);
    }
    Some(buf)
}

// @sace-calls zero_bytes
/// Reclamation: zero every marked string and byte buffer in place (before the tables are
/// cleared) and forget the marks.
pub(super) fn zero_marked(strings: &mut BTreeMap<i64, Vec<u8>>, bytes: &mut BTreeMap<i64, Vec<u8>>, secret: &mut BTreeSet<i64>) {
    for h in std::mem::take(secret) {
        if let Some(buf) = strings.get_mut(&h).or_else(|| bytes.get_mut(&h)) {
            zero_bytes(buf);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{mark, release_bytes, zero_bytes, zero_marked, zero_words};
    use std::collections::{BTreeMap, BTreeSet};

    // @sace-calls zero_bytes
    // @sace-calls zero_words
    #[test]
    fn zeroing_clears_every_byte_and_word() {
        let mut bytes = *b"0x5EC12E75EC12E7";
        zero_bytes(&mut bytes);
        assert_eq!(bytes, [0; 16]);
        let mut words = [0x005E_C12E_75EC_12E7_i64, -1, 7];
        zero_words(&mut words);
        assert_eq!(words, [0; 3]);
    }

    // @sace-calls mark
    // @sace-calls release_bytes
    /// A scrub only marks the buffer (an alias still reads it intact); the final release zeroes
    /// it, while unmarked and aliasing buffers are released untouched.
    #[test]
    fn marked_bytes_are_zeroed_only_at_their_final_release() {
        let mut table = BTreeMap::from([(1, b"pw".to_vec()), (2, b"pw".to_vec()), (3, b"pub".to_vec())]);
        let mut secret = BTreeSet::new();
        mark(&table, &mut secret, 1);
        mark(&table, &mut secret, 2);
        mark(&table, &mut secret, 0);
        mark(&table, &mut secret, 99);
        assert_eq!(secret, BTreeSet::from([1, 2]), "invalid and zero handles are a no-op");
        assert_eq!(table.get(&1).map(Vec::as_slice), Some(&b"pw"[..]), "a live alias still reads the secret");
        assert_eq!(release_bytes(&mut table, &mut secret, 1), Some(vec![0, 0]));
        assert_eq!(table.get(&2).map(Vec::as_slice), Some(&b"pw"[..]), "another buffer is not corrupted");
        assert_eq!(release_bytes(&mut table, &mut secret, 3), Some(b"pub".to_vec()), "unmarked buffers keep their bytes");
        assert_eq!(release_bytes(&mut table, &mut secret, 3), None);
        assert_eq!(secret, BTreeSet::from([2]));
    }

    // @sace-calls scrub_str
    // @sace-calls sal_rt_handle_release
    /// V2 App 3 P1-B6: the scope-exit release of a marked dynamic `String` is its final release:
    /// the buffer goes through [`release_bytes`], which zeroes it and consumes the mark.
    #[test]
    fn scope_exit_release_zeroes_a_marked_dynamic_string() {
        use crate::runtime::collections::sal_rt_handle_release;
        use crate::runtime::{insert_string, reset_runtime_state, with_state};
        reset_runtime_state();
        let h = with_state(|st| insert_string(st, b"hunter2-key".to_vec()));
        super::scrub_str(h);
        assert_eq!(with_state(|st| st.strings.get(&h).cloned()), Some(b"hunter2-key".to_vec()), "a live alias still reads it");
        assert_eq!(sal_rt_handle_release(h, 0), 1);
        assert!(with_state(|st| !st.strings.contains_key(&h) && st.secret.is_empty()), "freed through the zeroing release");
        assert_eq!(sal_rt_handle_release(h, 0), 0, "a second release is a silent no-op");
        reset_runtime_state();
    }

    // @sace-calls scrub_str
    // @sace-calls clone_str
    // @sace-calls sal_rt_str_clone
    /// Audit 2/2 L1: a secret-marked `String` never clones into a plain copy that would outlive
    /// its scrub unzeroed (`clone_str` is `None`, the export traps); a plain one still copies.
    #[test]
    fn str_clone_rejects_a_secret_marked_string() {
        use crate::runtime::collections::sal_rt_str_clone;
        use crate::runtime::words::clone_str;
        use crate::runtime::{insert_string, reset_runtime_state, with_state};
        reset_runtime_state();
        let h = with_state(|st| insert_string(st, b"hunter2-key".to_vec()));
        let plain = with_state(|st| clone_str(st, h));
        assert!(plain.is_some_and(|c| c != h), "a plain string clones to a fresh copy: {plain:?}");
        super::scrub_str(h);
        let live = with_state(|st| st.strings.len());
        assert_eq!(with_state(|st| clone_str(st, h)), None, "a secret string never clones");
        assert_eq!(sal_rt_str_clone(h), 0, "the export fails closed (sticky trap, null handle)");
        assert_eq!(with_state(|st| st.strings.len()), live, "no plain copy was allocated");
        reset_runtime_state();
    }

    // @sace-calls mark
    // @sace-calls zero_marked
    #[test]
    fn reclamation_zeroes_every_marked_string_and_bytes_buffer() {
        let mut strings = BTreeMap::from([(1, b"api-secret".to_vec()), (2, b"hello".to_vec())]);
        let mut bytes = BTreeMap::from([(3, vec![0xAB; 32])]);
        let mut secret = BTreeSet::new();
        mark(&strings, &mut secret, 1);
        mark(&bytes, &mut secret, 3);
        zero_marked(&mut strings, &mut bytes, &mut secret);
        assert_eq!(strings.get(&1), Some(&vec![0; 10]));
        assert_eq!(strings.get(&2).map(Vec::as_slice), Some(&b"hello"[..]));
        assert_eq!(bytes.get(&3), Some(&vec![0; 32]));
        assert!(secret.is_empty(), "the marks are consumed by reclamation");
    }
}
