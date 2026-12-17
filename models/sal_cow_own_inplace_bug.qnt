module sal_cow_own_inplace_bug {
  import sal_cow_own_core.* from "./sal_cow_own"

  // Planted bug: makeUnique skips the rc check and edits in place even when the box is shared (rc > 1), so the
  // write lands on an rc == 2 box and shows through every other handle, the snapshot included.
  action step = stepWith({ ...noBugs, inPlace: true })
}
