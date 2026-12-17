#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export NO_COLOR=1

printf 'Quint %s\n' "$(quint --version)"
for model in ./*.qnt; do
  printf 'Typechecking %s\n' "${model#./}"
  quint typecheck "$model"
done

run_bug() {
  local file="$1" seed="$2"
  shift 2
  local out
  if out=$(quint run "$file" --invariant=InvAll --max-samples=500 --max-steps=40 \
      --seed="$seed" --n-threads=1 --hide=before --invariants "$@" 2>&1); then
    printf '%s\nPlanted bug in %s passed unexpectedly.\n' "$out" "$file" >&2
    exit 1
  fi
  printf '%s\n' "$out"
  grep -q '^error: Invariant violated$' <<< "$out"
  grep -q '^\[State [0-9]' <<< "$out"
  for inv in "$@"; do
    grep -q "❌ ${inv}$" <<< "$out"
  done
}

printf '\n=== 1. Allocator Budget Model ===\n'
quint test sal_allocator_budget.qnt --seed=0x5a1
quint run sal_allocator_budget.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_allocator_budget_bug.qnt 0x22 InvZeroLeaksAtTopLevel InvExactRefcounts
run_bug sal_allocator_alias_bug.qnt 0x22 InvNoAliasedEdit

printf '\n=== 2. General Capability Sandbox Model ===\n'
quint test sal_capability_sandbox.qnt --seed=0x5a1
quint run sal_capability_sandbox.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_capability_sandbox_bug.qnt 0x22 InvLinearTokenNoReplay

printf '\n=== 3. Symbol Hot-Swap Model ===\n'
quint test sal_hotswap.qnt --seed=0x5a1
quint run sal_hotswap.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_hotswap_bug.qnt 0x22 InvNoCodeUseAfterFree
run_bug sal_hotswap_rollback_bug.qnt 0x22 InvStagedRollbackClean
run_bug sal_hotswap_pin_bug.qnt 0x22 InvEpochPinsExact

printf '\n=== 4. Multi-Actor DST Interleaving Model ===\n'
quint test sal_dst_interleaving.qnt --seed=0x5a1
quint run sal_dst_interleaving.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_dst_interleaving_bug.qnt 0x22 InvNoDuplicateExecution

printf '\n=== 5. Parallel Compiler & Cache Scheduler Model ===\n'
quint test sal_compiler_scheduler.qnt --seed=0x5a1
quint run sal_compiler_scheduler.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_compiler_scheduler_stale_bug.qnt 0x22 InvNoStalePublishedArtifact
run_bug sal_compiler_scheduler_cycle_bug.qnt 0x22 InvCycleSafeNoDeadlock
run_bug sal_compiler_dupwork_bug.qnt 0x22 InvZeroDuplicateWorkOnCacheHit

printf '\n=== 6. Decimal128 Handle Frame Scoping Model ===\n'
quint test sal_decimal_scope.qnt --seed=0x5a1
quint run sal_decimal_scope.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_decimal_scope_bug.qnt 0x22 InvNoUseAfterFree InvEditParamPreserved

printf '\n=== 7. WGSL GPU Compute Shader Model ===\n'
quint test sal_gpu_shader.qnt --seed=0x5a1
quint run sal_gpu_shader.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_gpu_shader_bug.qnt 0x22 InvNoOutOfBoundsAccess

printf '\n=== 8. Closures, Cancellation, may_suspend & Task-Scoped Regions Model ===\n'
quint test sal_closures_regions.qnt --seed=0x5a1
quint run sal_closures_regions.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_closures_alias_bug.qnt 0x22 InvCaptureExclusivity
run_bug sal_cancel_must_bug.qnt 0x22 InvMustConservation
run_bug sal_suspend_poly_bug.qnt 0x22 InvNonSuspendingNeverSuspends
run_bug sal_effect_poly_bug.qnt 0x22 InvEffectPolymorphism
run_bug sal_region_escape_bug.qnt 0x22 InvRegionNonEscape
run_bug sal_region_reclaim_bug.qnt 0x22 InvCollectiveReclaim

printf '\n=== 9. Post-Quantum CryptoPolicy, KeyRing & EphemeralNonce Model ===\n'
quint test sal_crypto_policy.qnt --seed=0x5a1
quint run sal_crypto_policy.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_crypto_downgrade_bug.qnt 0x22 InvStrictNoDowngrade
run_bug sal_crypto_nonce_bug.qnt 0x22 InvNonceSingleUse
run_bug sal_crypto_keyring_bug.qnt 0x22 InvKeyRingAtomic

printf '\n=== 10. Proof Cache, Check Elision & Solver Protocol Model ===\n'
quint test sal_proof_cache.qnt --seed=0x5a1
quint run sal_proof_cache.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_proof_cache_stale_bug.qnt 0x22 InvNoStaleProof
run_bug sal_proof_cache_callee_bug.qnt 0x22 InvNoStaleProof
run_bug sal_check_elision_export_bug.qnt 0x22 InvElidedRequiresHold
run_bug sal_solver_desync_bug.qnt 0x22 InvNoDesyncedVerdict
run_bug sal_cache_forgery_bug.qnt 0x22 InvNoForgedProof

printf '\n=== 11. SAL-7 Multi-Word Container Slot Ownership Model ===\n'
quint test sal_container_slots.qnt --seed=0x5a1
quint run sal_container_slots.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_container_slots_bug.qnt 0x22 InvRefcountConservation

printf '\n=== 12. Direct Ownership & Uniqueness Model ===\n'
quint test sal_direct_own.qnt --seed=0x5a1
quint run sal_direct_own.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_direct_own_bug.qnt 0x22 InvExclusiveUnique
run_bug sal_direct_own_noop_bug.qnt 0x22 InvExclusiveUnique

printf '\n=== 13. Copy-on-Write Own<T> Model ===\n'
quint test sal_cow_own.qnt --seed=0x5a1
quint run sal_cow_own.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_cow_own_inplace_bug.qnt 0x22 InvInPlaceUnique
run_bug sal_cow_own_kidrc_bug.qnt 0x22 InvExactRefcounts
run_bug sal_cow_own_secret_bug.qnt 0x22 InvSecretKept

printf '\n=== 14. ITF Trace Replay Vault Model (Wave 5B, `sal test --replay`) ===\n'
quint run sal_itf_vault.qnt --invariant=InvAll --max-samples=2000 --max-steps=40 \
  --seed=0x5a1 --n-threads=1 --verbosity=1
run_bug sal_itf_vault_overdraft_bug.qnt 0x22 InvNoOverdraft

printf '\nAll 14 Quint models and 33 nondeterministic planted negative bugs verified.\n'
