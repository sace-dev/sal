module sal_container_slots_bug {
  import sal_container_slots_core.* from "./sal_container_slots"

  // Planted bug: the final drop of a multi-word container buffer frees its slots without
  // releasing the nested child handles they own (a leaked child `List` per stored kid word).
  action step = stepWith(true)
}
