import SAL.Extract.Rt.Seq
import SAL.Extract.Rt.Wide
import SAL.Extract.Rt.CastSigned
import SAL.Extract.Rt.CastUnsigned
import SAL.Extract.Rt.CastWide
import SAL.Extract.Rt.Decimal
/-!
# `sal_ok`: the proof script of `sal emit lean` obligations

Part of the `sal emit lean` runtime prelude (see `SAL.Extract.Rt`). Kernel-checked tactics
only (`simp`, `split`, `grind`, `omega`): no native evaluation, no SAT certificates, no placeholders.
It alternates normalizing `SalRt.bind` sequencing under the hypotheses with splitting the
next `if` / `match` of the goal, then closes every case by simplification, or by `grind` /
`omega` after unfolding the `SalRt` check predicates to linear arithmetic.
-/
set_option autoImplicit false

-- The range checks stay folded while `sal_ok` normalizes: unifying a `SalRt.bind` lemma
-- against an `if` on one would otherwise evaluate its 64-bit bounds and exhaust the
-- recursion limit. The closers unfold them by name (the kernel ignores the attribute).
attribute [local irreducible] SalRt.addOkI16 SalRt.addOkI32 SalRt.addOkI64 SalRt.addOkI8 SalRt.addOkU16
  SalRt.addOkU32 SalRt.addOkU64 SalRt.addOkU8 SalRt.divOkI16 SalRt.divOkI32 SalRt.divOkI64 SalRt.divOkI8
  SalRt.divOkU16 SalRt.divOkU32 SalRt.divOkU64 SalRt.divOkU8 SalRt.inRangeI16 SalRt.inRangeI32
  SalRt.inRangeI64 SalRt.inRangeI8 SalRt.inRangeU16 SalRt.inRangeU32 SalRt.inRangeU64 SalRt.inRangeU8
  SalRt.mulOkI16 SalRt.mulOkI32 SalRt.mulOkI64 SalRt.mulOkI8 SalRt.mulOkU16 SalRt.mulOkU32
  SalRt.mulOkU64 SalRt.mulOkU8 SalRt.negOkI16 SalRt.negOkI32 SalRt.negOkI64 SalRt.negOkI8
  SalRt.negOkU16 SalRt.negOkU32 SalRt.negOkU64 SalRt.negOkU8 SalRt.subOkI16 SalRt.subOkI32
  SalRt.subOkI64 SalRt.subOkI8 SalRt.subOkU16 SalRt.subOkU32 SalRt.subOkU64 SalRt.subOkU8

namespace SalRt

theorem modLtU64_of_one_le (x d : UInt64) (h : 1 ≤ d) : x % d < d := UInt64.mod_lt x (UInt64.lt_of_lt_of_le (by decide) h)
theorem addOkU64_nat (a b : UInt64) : addOkU64 a b = decide (a.toNat + b.toNat < 2^64) := by
  apply Bool.eq_iff_iff.mpr; simp [addOkU64, inRangeU64, valU64]; omega
theorem subOkU64_nat (a b : UInt64) : subOkU64 a b = decide (b.toNat ≤ a.toNat) := by
  apply Bool.eq_iff_iff.mpr; simp [subOkU64, inRangeU64, valU64]; have := a.toNat_lt; omega
theorem mulOkU64_nat (a b : UInt64) : mulOkU64 a b = decide (a.toNat * b.toNat < 2^64) := by
  apply Bool.eq_iff_iff.mpr; simp [mulOkU64, inRangeU64, valU64]; omega
theorem modLt_nat (a b : Nat) (h : b ≠ 0) : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero h)
grind_pattern modLt_nat => a % b
theorem mul_mod2 (a b : Nat) : a % 2 * (b % 2) = if a % 2 = 1 ∧ b % 2 = 1 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;> rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
theorem ite_prop_both {c : Prop} [Decidable c] (p q : Prop) : (if c then p else q) ↔ ((c → p) ∧ (¬c → q)) := by split <;> simp [*]
theorem ite_prop_false {c : Prop} [Decidable c] (p : Prop) : (if c then p else False) ↔ (c ∧ p) := by split <;> simp [*]
theorem ite_prop_true_r {c : Prop} [Decidable c] (p : Prop) : (if c then p else True) ↔ (c → p) := by split <;> simp [*]
theorem ite_prop_true_l {c : Prop} [Decidable c] (q : Prop) : (if c then True else q) ↔ (¬c → q) := by split <;> simp [*]
theorem byteMask (i : Nat) : (255#32).getLsbD i = decide (i < 8) := Nat.testBit_two_pow_sub_one 8 i
theorem wordMask (i : Nat) : (4294967295#64).getLsbD i = decide (i < 32) := Nat.testBit_two_pow_sub_one 32 i
theorem divI64_toInt_of_nonneg (a b : Int64) (ha : 0 ≤ a.toInt) (hb : 0 < b.toInt) : (a / b).toInt = a.toInt / b.toInt := by
  rw [Int64.toInt_div_of_ne_right a b (by intro h; subst h; simp at hb), Int.tdiv_eq_ediv_of_nonneg ha]
theorem addI64_toInt (a b : Int64) (h1 : -9223372036854775808 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt ≤ 9223372036854775807) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]; simp only [Int.bmod]; split <;> omega
-- A checked read of an array literal yields one of its listed elements.
theorem arrayGetD_mem {α : Type} [Inhabited α] {a : Array α} {i : Int64} {x : α} (hx : arrayGetD a i = x)
    (h : indexOk a.size (valI64 i) = true) : x ∈ a.toList := by
  have hr : 0 ≤ i.toInt ∧ i.toInt < a.size := of_decide_eq_true h
  subst hx; unfold arrayGetD; rw [Array.getD, dite_eq_left_of_eq_true (eq_true (by omega))]; simp

end SalRt

-- Reason about one arbitrary bit. The only arithmetic left is on lane offsets.
macro "sal_bits" : tactic => `(tactic| (
  first | apply UInt32.toBitVec_inj.mp | apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight, UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_xor,
    UInt32.toBitVec_not, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, UInt64.toBitVec_and, UInt64.toBitVec_or,
    UInt64.toBitVec_xor, UInt64.toBitVec_not, SalRt.cvtU8U32_bits, SalRt.cvtU32U8_bits, SalRt.cvtU32U64_bits,
    SalRt.cvtU64U32_bits, SalRt.byteMask, SalRt.wordMask, -BitVec.getLsbD_eq_getElem] <;> grind))

-- Linear exitWP proof for straight-line UInt64 noFault goals without exponential bind splitting.
-- Always-passing widened-`UInt128` checks fold away first (literal side conditions by `Nat` simprocs).
macro "sal_nofault" : tactic => `(tactic| (
  apply (show ∀ {α : Type} (x : Except SalRt.SalFault α) (e : SalRt.SalFault), SalRt.exitWP x (fun _ => True) → x ≠ .error e from by intro α x e; cases x <;> simp)
  simp only [Nat.reduceLeDiff, Nat.reduceLT, SalRt.exitWP_ok, SalRt.exitWP_error, SalRt.exitWP_bind, SalRt.exitWP_ite, SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, Except.ok.injEq, reduceCtorEq, ite_true, ite_false,
    SalRt.addOkU128_cvtU64_lit, SalRt.addOkU128_lit_cvtU64, SalRt.addOkU128_cvtU64_cvtU64, SalRt.mulOkU128_cvtU64_lit, SalRt.mulOkU128_lit_cvtU64, SalRt.mulOkU128_cvtU64_cvtU64, SalRt.inRangeU64_and_lit, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, ne_eq, SalRt.ite_prop_both, SalRt.ite_prop_false, SalRt.ite_prop_true_r, SalRt.ite_prop_true_l]
  repeat' (first | (apply And.intro) | (intro) | (split at *))
  all_goals (first | trivial | omega | (simp only [SalRt.nonZeroU64, SalRt.divOkU64, SalRt.addOkU64_nat, SalRt.subOkU64_nat, SalRt.mulOkU64_nat, SalRt.countOk, SalRt.inRangeU64, SalRt.valU64, SalRt.subOkU32, SalRt.inRangeU32, SalRt.valU32, UInt32.le_iff_toNat_le, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Int.toNat_natCast, decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Nat.reduceMod, Nat.reducePow, reduceCtorEq, SalRt.mul_mod2] at * <;> first | omega | (open scoped SalRt.Bits in grind (ematch := 2) [UInt64.toNat_lt, UInt32.toNat_lt])))))

-- Replace each literal-array read by a case per element: linear, unlike unfolding `getD`.
macro "sal_lit" : tactic => `(tactic| (
  first
    | (generalize hx : (SalRt.arrayGetD _ _ : Int64) = x at *; have hm := SalRt.arrayGetD_mem hx (by assumption))
    | (generalize hx : (SalRt.arrayGetD _ _ : UInt64) = x at *; have hm := SalRt.arrayGetD_mem hx (by assumption))
    | (generalize hx : (SalRt.arrayGetD _ _ : Int32) = x at *; have hm := SalRt.arrayGetD_mem hx (by assumption))
    | (generalize hx : (SalRt.arrayGetD _ _ : UInt32) = x at *; have hm := SalRt.arrayGetD_mem hx (by assumption))
    | (generalize hx : (SalRt.arrayGetD _ _ : UInt8) = x at *; have hm := SalRt.arrayGetD_mem hx (by assumption))
  simp only [List.toList_toArray, List.mem_cons, List.not_mem_nil, or_false] at hm
  repeat' (obtain rfl | hm := hm)
  all_goals simp_all))

macro "sal_ok" : tactic => `(tactic| (
  repeat' (first
    | (simp_all (config := { contextual := false }) only [SalRt.bind_ok, SalRt.bind_error, SalRt.bind_ret, SalRt.bind_assoc, SalRt.holds_ok, SalRt.holds_error, Except.ok.injEq, reduceCtorEq, ite_true, ite_false, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true, Bool.not_eq_false, not_false_eq_true, ne_eq, SalRt.modLtU64_of_one_le, Bool.not_eq_true', Bool.not_eq_false', Bool.not_true, Bool.not_false, Bool.not_not, Bool.true_eq_false, Bool.false_eq_true, decide_true, decide_false, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, beq_self_eq_true, bne_self_eq_false, not_true_eq_false, and_true, true_and, and_false, false_and, or_true, true_or, or_false, false_or, imp_self, true_implies, false_implies, implies_true])
    | split)
  all_goals (first
    | (solve | sal_dec) | ((try simp_all) <;> sal_bits)
    | (solve | (simp_all [SalRt.nonZeroU64, SalRt.divOkU64, SalRt.addOkU64_nat, SalRt.subOkU64_nat, SalRt.inRangeU64, SalRt.valU64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] <;> (try simp only [SalRt.countOk, Int.toNat_natCast, decide_eq_true_eq, decide_eq_false_iff_not, Nat.reduceMod, Nat.reducePow] at *) <;> omega))
    | (solve | ((try simp only [SalRt.bind_ite] at *); simp_all [SalRt.nonZeroU64, SalRt.addOkU64_nat, SalRt.subOkU64_nat, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_inj.symm] <;> (open scoped SalRt in grind [SalRt.modLt_nat, UInt64.toNat_lt])))
    | (solve | ((try simp only [SalRt.bind_ite] at *); simp_all [SalRt.nonZeroU64, SalRt.addOkU64_nat, SalRt.subOkU64_nat, SalRt.valU64, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_sub, UInt64.toNat_div, UInt64.toNat_mod, UInt64.toNat_ofNat, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_inj.symm, -UInt64.toNat_and, -UInt64.toNat_xor, -UInt64.toNat_or, -UInt64.toNat_shiftLeft] <;> (try simp only [SalRt.countOk, SalRt.valU64, Int.toNat_natCast, decide_eq_true_eq, decide_eq_false_iff_not, Nat.reduceMod, Nat.reducePow] at *) <;> (open scoped SalRt SalRt.Bits in grind (ematch := 2) [SalRt.modLt_nat, Nat.mod_eq_of_lt, UInt64.toNat_lt, UInt32.toNat_lt])))
    | ((try simp_all [SalRt.modLtU8, SalRt.modLtU16, SalRt.modLtU32, SalRt.modLtU64, SalRt.modLtI8, SalRt.modLtI16, SalRt.modLtI32, SalRt.modLtI64, SalRt.modNonnegI8, SalRt.modNonnegI16, SalRt.modNonnegI32, SalRt.modNonnegI64,
        SalRt.andNotOrSelfU32, SalRt.andNotOrSelfU64, SalRt.bitSetReadU32, SalRt.bitSetReadU64, SalRt.countOk, SalRt.indexOk, SalRt.subSliceOk, SalRt.valI8, SalRt.inRangeI8, SalRt.addOkI8, SalRt.subOkI8, SalRt.mulOkI8,
        SalRt.negOkI8, SalRt.nonZeroI8, SalRt.divOkI8, SalRt.valI16, SalRt.inRangeI16, SalRt.addOkI16, SalRt.subOkI16, SalRt.mulOkI16, SalRt.negOkI16, SalRt.nonZeroI16, SalRt.divOkI16, SalRt.valI32, SalRt.inRangeI32,
        SalRt.addOkI32, SalRt.subOkI32, SalRt.mulOkI32, SalRt.negOkI32, SalRt.nonZeroI32, SalRt.divOkI32, SalRt.valI128, SalRt.inRangeI128, SalRt.addOkI128, SalRt.subOkI128, SalRt.mulOkI128, SalRt.negOkI128,
        SalRt.nonZeroI128, SalRt.divOkI128, SalRt.valU128, SalRt.inRangeU128, SalRt.addOkU128, SalRt.subOkU128, SalRt.mulOkU128, SalRt.negOkU128, SalRt.nonZeroU128, SalRt.divOkU128, SalRt.valI64, SalRt.inRangeI64,
        SalRt.addOkI64, SalRt.subOkI64, SalRt.mulOkI64, SalRt.negOkI64, SalRt.nonZeroI64, SalRt.divOkI64, SalRt.valU8, SalRt.inRangeU8, SalRt.addOkU8, SalRt.subOkU8, SalRt.mulOkU8, SalRt.negOkU8, SalRt.nonZeroU8,
        SalRt.divOkU8, SalRt.valU16, SalRt.inRangeU16, SalRt.addOkU16, SalRt.subOkU16, SalRt.mulOkU16, SalRt.negOkU16, SalRt.nonZeroU16, SalRt.divOkU16, SalRt.valU32, SalRt.inRangeU32, SalRt.addOkU32, SalRt.subOkU32,
        SalRt.mulOkU32, SalRt.negOkU32, SalRt.nonZeroU32, SalRt.divOkU32, SalRt.valU64, SalRt.inRangeU64, SalRt.addOkU64, SalRt.subOkU64, SalRt.mulOkU64, SalRt.negOkU64, SalRt.nonZeroU64, SalRt.divOkU64, SalRt.cvtI8I16,
        SalRt.cvtI8I32, SalRt.cvtI8I64, SalRt.cvtI8U8, SalRt.cvtI8U16, SalRt.cvtI8U32, SalRt.cvtI8U64, SalRt.cvtI16I8, SalRt.cvtI16I32, SalRt.cvtI16I64, SalRt.cvtI16U8, SalRt.cvtI16U16, SalRt.cvtI16U32, SalRt.cvtI16U64,
        SalRt.cvtI32I8, SalRt.cvtI32I16, SalRt.cvtI32I64, SalRt.cvtI32U8, SalRt.cvtI32U16, SalRt.cvtI32U32, SalRt.cvtI32U64, SalRt.cvtI64I8, SalRt.cvtI64I16, SalRt.cvtI64I32, SalRt.cvtI64U8, SalRt.cvtI64U16,
        SalRt.cvtI64U32, SalRt.cvtI64U64, SalRt.cvtU8I8, SalRt.cvtU8I16, SalRt.cvtU8I32, SalRt.cvtU8I64, SalRt.cvtU8U16, SalRt.cvtU8U32, SalRt.cvtU8U64, SalRt.cvtU16I8, SalRt.cvtU16I16, SalRt.cvtU16I32,
        SalRt.cvtU16I64, SalRt.cvtU16U8, SalRt.cvtU16U32, SalRt.cvtU16U64, SalRt.cvtU32I8, SalRt.cvtU32I16, SalRt.cvtU32I32, SalRt.cvtU32I64, SalRt.cvtU32U8, SalRt.cvtU32U16, SalRt.cvtU32U64, SalRt.cvtU64I8,
        SalRt.cvtU64I16, SalRt.cvtU64I32, SalRt.cvtU64I64, SalRt.cvtU64U8, SalRt.cvtU64U16, SalRt.cvtU64U32]) <;> grind)
    | grind [SalRt.cvtI64U64_toNat, SalRt.cvtU64I64_toInt, SalRt.cvtU32U64_toNat]
    | (simp_all [SalRt.valI64, SalRt.inRangeI64, SalRt.addOkI64, SalRt.valU64, SalRt.inRangeU64, SalRt.addOkU64, SalRt.subOkU64] <;> grind [SalRt.cvtI64U64_toNat, SalRt.cvtU64I64_toInt, SalRt.cvtU32U64_toNat])
    | ((try simp_all [SalRt.valI64, SalRt.inRangeI64, SalRt.valU8, SalRt.valU16, SalRt.valU32, SalRt.addOkI64, SalRt.subOkI64, SalRt.mulOkI64, SalRt.indexOk, SalRt.seqSliceOk]) <;> grind [SalRt.cvtU8I64_toInt, SalRt.cvtU16I64_toInt, SalRt.cvtU32I64_toInt])
    | (solve | (simp_all [-Int64.toInt_div, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, SalRt.divI64_toInt_of_nonneg, SalRt.inRangeU64, SalRt.valI64, SalRt.mulOkU64_nat, SalRt.cvtI64U64_toNat] <;> (try simp only [Int64.toNatClampNeg] at *) <;> omega))
    | (solve | (simp_all [-Int64.toInt_div, -Int64.toInt_mod, -Int64.toInt_add, Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, SalRt.addOkI64, SalRt.subOkI64, SalRt.mulOkI64, SalRt.inRangeI64, SalRt.valI64] <;> simp (disch := omega) only [SalRt.addI64_toInt, Int64.toInt_mod, Int.tmod_eq_emod_of_nonneg] at * <;> first | omega | exact Int.emod_lt_of_pos _ (by omega) | (rename_i h; exact absurd h (Int.not_lt.mpr (Int.emod_nonneg _ (by omega))))))
    | (solve | sal_lit)
    | omega)))
