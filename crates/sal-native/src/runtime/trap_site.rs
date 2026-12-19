//! Located JIT traps (SAL audit #10): the trap-site id a JIT cold trap block records next to
//! its `TRAP_*` code.
//!
//! A Cranelift JIT function whose trap check has a SAL source span (see
//! [`sal_mir::trap_site`]) branches, only when the check fails, to a cold block of its own that
//! calls [`sal_rt_set_trap_site`] instead of `sal_rt_set_trap`: the non-trapping path runs
//! exactly the instructions it ran before. The id indexes the `CompiledModule`'s site table
//! (`1`-based, `0`: none) and is kept for the first trap only, like its code. `sal_rt_set_trap`
//! itself is unchanged, so AOT objects and `libsal_rt.a` never see a site.
//!
//! `CompiledModule` reads the pair with [`take_trap_info`] and formats
//! `JitError::RuntimeTrap` as e.g. ``overflow at line 12:10 in `f` (`a + b`)``; a trap without
//! a site keeps the bare `TrapCode` short name.

use super::{LAST_TRAP_CODE, sal_rt_set_trap, take_trap};
use std::cell::Cell;

thread_local! {
    /// Site id of the first JIT trap since the last [`take_trap_info`] (`0`: none recorded).
    static LAST_TRAP_SITE: Cell<u32> = const { Cell::new(0) };
}

// @sace-calls sal_rt_set_trap
/// Record a JIT trap with `code` (exactly as `sal_rt_set_trap`) raised at trap site `site_id`
/// of the running JIT module; the site is kept only when this is the first trap (returns `0`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_rt_set_trap_site(code: i64, site_id: i64) -> i64 {
    let first = LAST_TRAP_CODE.try_with(|last| last.get() == 0).unwrap_or(false);
    if first {
        let site = u32::try_from(site_id).unwrap_or(0);
        let _ = LAST_TRAP_SITE.try_with(|last| last.set(site));
    }
    sal_rt_set_trap(code)
}

/// Take (and clear) this thread's recorded trap-site id (`0`: none).
pub(crate) fn take_site() -> u32 {
    LAST_TRAP_SITE.try_with(|last| last.replace(0)).unwrap_or(0)
}

// @sace-calls take_site
// @sace-calls take_trap
/// [`take_trap`] plus the site id the trap recorded (`0` when it recorded none, as for a
/// runtime builtin error or an unlocated check).
pub fn take_trap_info() -> Option<(u8, u32)> {
    let site = take_site();
    take_trap().map(|code| (code, site))
}

#[cfg(test)]
mod tests {
    use super::{sal_rt_set_trap_site, take_trap_info};
    use crate::runtime::{sal_rt_set_trap, take_trap};

    // @sace-calls sal_rt_set_trap_site
    // @sace-calls take_trap_info
    #[test]
    fn the_first_trap_keeps_its_site_and_take_trap_clears_it() {
        let _ = take_trap_info();
        assert_eq!(sal_rt_set_trap_site(1, 7), 0);
        assert_eq!(sal_rt_set_trap_site(5, 9), 0, "a later trap keeps the first code and site");
        assert_eq!(take_trap_info(), Some((1, 7)));
        assert_eq!(take_trap_info(), None);
        assert_eq!(sal_rt_set_trap(5), 0);
        assert_eq!(take_trap_info(), Some((5, 0)), "an unlocated trap reports no site");
        let _ = sal_rt_set_trap_site(4, 3);
        assert_eq!(take_trap(), Some(4));
        assert_eq!(sal_rt_set_trap(1), 0);
        assert_eq!(take_trap_info(), Some((1, 0)), "take_trap clears a recorded site");
    }

    // @sace-calls sal_rt_set_trap_site
    // @sace-calls take_trap_info
    #[test]
    fn an_out_of_range_site_id_is_recorded_as_unlocated() {
        let _ = take_trap_info();
        assert_eq!(sal_rt_set_trap_site(3, -1), 0);
        assert_eq!(take_trap_info(), Some((3, 0)), "a negative id is no site");
        assert_eq!(sal_rt_set_trap_site(3, i64::from(u32::MAX) + 1), 0);
        assert_eq!(take_trap_info(), Some((3, 0)), "an id past `u32` is no site");
        assert_eq!(take_trap_info(), None);
    }
}
