module sal_direct_own_bug {
  import sal_direct_own_core.* from "./sal_direct_own"

  // Planted bug: CopyAlias (and a branch-local copy before its CFG join) leaves the source
  // `Exclusive` instead of downgrading it to `Shared`, so a later mutation takes the
  // `InPlaceReuse` fast path on an `rc == 2` cell (and a drop takes `DirectFree`).
  action step = stepWith(true, false)
}
