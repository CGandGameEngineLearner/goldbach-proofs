module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure PairFilterLogUpdateCommData (c d a I z : ℕ) : Prop where
  two : 2 ≤ z
  load : ∀ α ≤ 2 ^ I, c ^ I * (α + 2) ≤ z
  arity : 2 ^ I ≤ z
  index : c * I * (d * 2) * z ≤ 2 ^ (a * I)
  cells : c ^ (I + 1) * (d * 2) * (z + z ^ c) ≤ 2 ^ (a * I)
  inlInProof_11 : c * 2 ^ I * z ≤ 2 ^ (a * I)
  tags : d * (d * 2) * z ≤ 2 ^ (a * I)
  last : c ^ I * (z + z ^ c) + 1 + d * (2 * z) + z ^ 2 ≤ 2 ^ (a * I)

lemma powBoundInProof_127 (c I : ℕ) : c ^ I ≤ 2 ^ (c * I) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

lemma sqrtBound {c d a I : ℕ} (hI : 1 ≤ I) (ha : (c + 3) * (2 * c + 2 * d + 20) ≤ a) :
    PairFilterLogUpdateCommData c d a I (2 ^ ((c + 3) * I)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = 2 ^ ((c + 3) * I) := ⟨_, rfl⟩
  have e : (c + 3) * I = c * I + 3 * I := add_mul ..
  have zeroMembership_2 : 2 ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact subInProof_7 (by omega)
  have zc : c ^ I ≤ z ^ 1 := by rw [pow_one, hz]; exact (powBoundInProof_127 c I).trans (subInProof_7 (by omega))
  have z2Impl : 2 ≤ z := le_trans (subInProof_7 hI : 2 ^ 1 ≤ _) (zeroMembership_2.trans_eq (pow_one z))
  have : Fact (2 ≤ z) := ⟨z2Impl⟩
  have zzImpl : z ≤ z ^ 1 := (pow_one z).ge
  have existsEqNegOfNatSmul : I ≤ z ^ 1 := Nat.lt_two_pow_self.le.trans zeroMembership_2
  have cardIdentityEqZero : d * 2 ≤ z ^ (d + 2) := castMatrix_2 (aLePow_3 _) (aLePow_3 _)
  have top : ∀ {t i}, t ≤ z ^ i → i ≤ 2 * c + 2 * d + 20 → t ≤ 2 ^ (a * I) := fun h h' =>
    (h.trans (powBoundInProof_46 h')).trans (by
      rw [hz, ← pow_mul, mul_right_comm]
      exact subInProof_7 (Nat.mul_le_mul_right _ ha))
  rw [← hz]
  refine ⟨z2Impl, fun α hα => ?_, zeroMembership_2.trans_eq (pow_one z), top (castMatrix_2 (castMatrix_2 (castMatrix_2 (aLePow_3 c) existsEqNegOfNatSmul) cardIdentityEqZero) zzImpl) (by omega),
    top (castMatrix_2 (castMatrix_2 (castMatrix_2 zc (aLePow_3 c)) cardIdentityEqZero) (addLePow_4 zzImpl le_rfl)) (by omega),
    top (castMatrix_2 (castMatrix_2 (aLePow_3 c) zeroMembership_2) zzImpl) (by omega), top (castMatrix_2 (castMatrix_2 (aLePow_3 d) cardIdentityEqZero) zzImpl) (by omega),
    top (addLePow_4 (addLePow_4 (addLePow_4 (castMatrix_2 zc (addLePow_4 zzImpl le_rfl)) (aLePow_3 1)) (castMatrix_2 (aLePow_3 d) (castMatrix_2 (aLePow_3 2) zzImpl))) le_rfl)
      (by omega)⟩
  rw [hz, e, pow_add]
  refine Nat.mul_le_mul (powBoundInProof_127 c I) (le_trans ?_ (subInProof_7 (by omega : I + 2 ≤ _)))
  have : 0 < 2 ^ I := by positivity
  rw [pow_add]
  omega

lemma logBound {c f a I α y T' : ℕ} (ha : c + f ≤ a) (hα : 3 ≤ α) (hy : 1 ≤ y) (h : α ^ 2 * y * 2 ^ (a * I) ≤ 2 ^ T') :
    ∃ s, T' = s + f * I ∧ c ^ I * (2 * α * y) < 2 ^ s := by
  have h0 : 0 < α ^ 2 * y := by positivity
  have t1 : α ^ 2 * y * 2 ^ (c * I + f * I) ≤ 2 ^ T' :=
    (Nat.mul_le_mul_left _ (subInProof_7 (by rw [← add_mul]; exact Nat.mul_le_mul_right _ ha))).trans h
  obtain ⟨s, rfl⟩ : ∃ s, T' = s + f * I := Nat.exists_eq_add_of_le' (le_of_add_le_right
    ((Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.le_mul_of_pos_left _ h0).trans t1)))
  rw [pow_add 2, pow_add 2 s, ← mul_assoc, Nat.mul_le_mul_right_iff (by positivity)] at t1
  refine ⟨s, rfl, lt_of_lt_of_le ?_ t1⟩
  rw [mul_comm]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by nlinarith) hy) (powBoundInProof_127 c I)
    (by positivity)

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
