import SAL.Prove.Core
import SAL.Prove.Semantics
import SAL.Prove.Interval
import SAL.Prove.IntervalCall
import SAL.Prove.SmtVcSoundness
import SAL.Prove.CheckElisionSoundness
import SAL.Prove.ProofCacheSoundness

/-!
# `sal prove` soundness

Machine-checked justification of the `sal-prove` pipeline (kernel-checked, standard axioms only):
Tier 0 intervals (`Interval`) and call-site `requires` (`IntervalCall`), SMT verification conditions and model replay (`SmtVcSoundness`),
contract-check elision (`CheckElisionSoundness`), and the proof cache (`ProofCacheSoundness`).
Independent of the SACE model (`SAL.Sace` is never imported).
-/
