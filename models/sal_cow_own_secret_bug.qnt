module sal_cow_own_secret_bug {
  import sal_cow_own_core.* from "./sal_cow_own"

  // Planted bug: makeUnique copies a Secret<Own<T>> box without its secret mark, so the private copy escapes the
  // zero-scrub at its final release.
  action step = stepWith({ ...noBugs, dropSecret: true })
}
