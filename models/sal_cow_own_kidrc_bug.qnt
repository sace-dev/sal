module sal_cow_own_kidrc_bug {
  import sal_cow_own_core.* from "./sal_cow_own"

  // Planted bug: the single-node path copy duplicates the child link without the O(1) rc += 1 on the child, so the
  // child is under-counted (and freed while the original still links it once either parent drops).
  action step = stepWith({ ...noBugs, skipKidRc: true })
}
