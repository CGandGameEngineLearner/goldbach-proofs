import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan

section

noncomputable section

namespace ExplicitBounds.DepRelTheory


private theorem arithmeticStrictBound_7 {d : ℕ} (κ : ℕ) (hd : 1 ≤ d) : κ < Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) :=
  Nat.lt_of_lt_of_le κ.lt_succ_self (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))

private theorem arithmeticIdentity_36 (d r s l m κ : ℕ) :
    Arithmetic.modularFormCard.powEqMul d r s l m κ =
      d * (100 * (r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d +
          1))) := by
  rw [Arithmetic.modularFormCard.powEqMul]; ring

private theorem arithmeticBound_35 (r s l m : ℕ) :
    arithmeticSubmodule_2 r s l m ≤ 36 * (r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1))) :=
  calc arithmeticSubmodule_2 r s l m = 36 * (r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s))) :=
      by rw [arithmeticSubmodule_2]; ring
    _ ≤ 36 * (r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1))) := by gcongr 36 * (_ * (_ * ?_)); omega

theorem smallBound (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    r ^ 2 < Arithmetic.modularFormCard.powEqMul d r s l m κ ∧ κ < Arithmetic.modularFormCard.powEqMul d r s l m κ ∧ arithmeticSubmodule_2 r s l m ≤
        Arithmetic.modularFormCard.powEqMul d r s l m κ := by
  have hG := arithmeticStrictBound_7 κ hd
  have hr2Impl : r ^ 2 ≤ r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) :=
    (Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hκ : κ < r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) :=
    hG.trans_le (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hA := arithmeticIdentity_36 d r s l m κ ▸ Nat.le_mul_of_pos_left
    (100 * (r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1))) + 100 * (r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1)))
        hd
  have hK := arithmeticBound_35 r s l m
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem addLeArithmetic_3 (d r s l m κ δ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hδ : δ ≤ κ) :
    d * (arithmeticSubmodule_2 r s l m + 2 * arithmeticSubmodule r s l m + (r + 1) * δ) ≤ Arithmetic.modularFormCard.powEqMul d r s l m
        κ / 2 := by
  have hR : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hF : arithmeticSubmodule r s l m ≤ r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1)) :=
    calc arithmeticSubmodule r s l m ≤ Arithmetic.modularFormCard.submoduleInProof_26 m * (r * (l + s + 1)) := by
          rw [arithmeticSubmodule]; gcongr
          exact (Nat.sub_le _ _).trans (by gcongr <;> omega)
      _ = r * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1)) := by ring
      _ ≤ r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1)) := by gcongr
  have hPowEqInvMulCancel : (r + 1) * δ ≤ 2 * (r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1)) :=
    calc (r + 1) * δ ≤ (2 * r ^ 4) * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) :=
          Nat.mul_le_mul (by omega) (hδ.trans (arithmeticStrictBound_7 κ hd).le)
      _ = 2 * (r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1)) := by ring
  have hK := arithmeticBound_35 r s l m
  rw [arithmeticIdentity_36, show ∀ x y : ℕ, d * (100 * x + 100 * y) = 2 * (d * (50 * x + 50 * y)) by
    intros; ring, Nat.mul_div_cancel_left _ two_pos]
  exact Nat.mul_le_mul_left _ (by omega)

theorem arithmeticBound_11 (d r s l m κ : ℕ) (hr : 2 ≤ r) :
    d * (arithmeticSubmodule_2 r s l m + Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1))) ≤ Arithmetic.modularFormCard.powEqMul d r s l m
        κ := by
  have hT : Arithmetic.modularFormCard.submoduleInProof_26 m * (l - (2 * s + 1)) ≤ r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1)) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega)))
  have hK := arithmeticBound_35 r s l m
  rw [arithmeticIdentity_36]
  exact Nat.mul_le_mul_left _ (by omega)

end ExplicitBounds.DepRelTheory
