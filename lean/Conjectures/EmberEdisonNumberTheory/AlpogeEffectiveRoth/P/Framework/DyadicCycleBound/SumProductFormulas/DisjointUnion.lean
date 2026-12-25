module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.GetLeftBind

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section

namespace LocPosCondition
variable {𝓛 : MatrixSubmoduleSrcData} {N q s : ℕ}

def CardSubmoduleCondition (𝓛 : MatrixSubmoduleSrcData) (N : ℕ) : Prop :=
  card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) + 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π + 𝓛.SubmoduleMatrixCondition + 𝓛.matrixInProof_10 + 1) ≤ N

namespace CardSubmoduleCondition
variable (h : CardSubmoduleCondition 𝓛 N)
include h
lemma cardLeN : card (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) + card (ElimInrCondition_2 𝓛) ≤ N := by
  have e : card (ElimInrCondition_2 𝓛) = 2 ^ 𝓛.T * 𝓛.SubmoduleMatrixCondition := by simp
  rw [Fintype.card_prod, e]
  simp only [CardSubmoduleCondition, mul_add] at h
  omega
lemma cardLeMul : card 𝓛.matrixInProof_2 + 1 ≤ 2 * N := by
  have e : card 𝓛.matrixInProof_2 = 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) + 2 * (2 ^ 𝓛.T * 𝓛.SubmoduleMatrixCondition) + 2 ^ 𝓛.T * 𝓛.matrixInProof_10 := by simp; ring
  have := Nat.two_pow_pos 𝓛.T
  simp only [CardSubmoduleCondition, mul_add, mul_one] at h
  omega
lemma cardLeN_3 : card 𝓛.matrixSubmodule_2 * card 𝓛.Ls ≤ N := by simp only [CardSubmoduleCondition, mul_add] at h; omega
lemma existsMatrixDiagonal : 2 ^ 𝓛.T ≤ N := by simp only [CardSubmoduleCondition, mul_add] at h; omega

variable {subgroupInProof : Type} [Fintype subgroupInProof]
lemma cardLeMul_2 (h3 : card subgroupInProof + 2 * 𝓛.T + 4 ≤ q) :
    card 𝓛.matrixSubmodule_2 * card (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ≤ N * q := by
  have a : card ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit) ≤ q := by simp; omega
  have b : card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) ≤ N := le_of_add_le_left h
  rw [Fintype.card_sum, Fintype.card_prod 𝓛.submoduleInProof_25]
  calc _ ≤ card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls * q + card 𝓛.submoduleInProof_25 * q) := by
        gcongr; exact Nat.le_mul_of_pos_right _ (by omega)
    _ = card 𝓛.matrixSubmodule_2 * (card 𝓛.Ls + card 𝓛.submoduleInProof_25) * q := by ring
    _ ≤ _ := by gcongr
lemma cardLeMul_9 (h3 : 2 * 𝓛.T + 1 ≤ q) : card ((𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) ≤ N * q := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul (le_of_add_le_left h.cardLeN) (by simp; omega)
lemma framePre (h3 : 𝓛.b + 1 ≤ q) : card (𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) ≤ 2 * (N * q) := by
  rw [Fintype.card_prod, ← mul_assoc]
  exact Nat.mul_le_mul (le_of_add_le_left h.cardLeMul) (by simpa)
lemma maximalIdealEqLog (h3 : card subgroupInProof + 1 ≤ q) : card (Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) ≤ N * q := by
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul (le_of_add_le_right h.cardLeN) (by simpa)
lemma cardLeMul_7 (h3 : 𝓛.b + 2 * 𝓛.T + 1 ≤ q) :
    card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
      (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b))) ≤ 5 * (N * q) := by
  have e : card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
      (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b))) = card 𝓛.matrixSubmodule_2 * card 𝓛.Ls +
      card ((𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) + card (𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) + 2 ^ 𝓛.T := by simp; ring
  have := h.cardLeN_3
  have := h.existsMatrixDiagonal
  have := h.cardLeMul_9 (q := q) (by omega)
  have := h.framePre (q := q) (by omega)
  have := Nat.le_mul_of_pos_right N (show 0 < q by omega)
  omega
lemma disjointUnionImpl (h3 : card subgroupInProof + 𝓛.b + 2 * 𝓛.T + 100 ≤ q) :
    card ((((𝓛.matrixSubmodule_2 × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × ((Bool ⊕ 𝓛.submoduleSubmonoidEnd) ⊕ Option subgroupInProof ⊕ Unit)) ⊕ Unit) ⊕ Fin (card (ElimInrCondition_2 𝓛)) × Option subgroupInProof) ⊕
      (𝓛.matrixSubmodule_2 × 𝓛.submoduleInProof_25) × Option 𝓛.submoduleSubmonoidEnd) ⊕ 𝓛.matrixInProof_2 × Option (Fin 𝓛.b)) +
    (s + 16 * 2 ^ card Empty + 3 * N * q ^ 4 + 3 * N * q ^ 4 + 3 * N * q ^ 4 +
      card (zMod 𝓛.T × Option ((Fin (𝓛.H + 1) × 𝓛.TwoNegCondition) × (𝓛.Ls ⊕ 𝓛.submoduleInProof_25 × Option 𝓛.submoduleSubmonoidEnd) ⊕
        (𝓛.matrixSubmodule ⊕ Fin 𝓛.SubmoduleMatrixCondition × Bool ⊕ Fin 𝓛.matrixInProof_10) × Option (Fin 𝓛.b)))) ≤ s + N * q ^ 100 := by
  have := h.cardLeMul_2 (subgroupInProof := subgroupInProof) (q := q) (by omega)
  have := h.cardLeMul_9 (q := q) (by omega)
  have := h.framePre (q := q) (by omega)
  have := h.maximalIdealEqLog (subgroupInProof := subgroupInProof) (q := q) (by omega)
  have := h.cardLeMul_7 (q := q) (by omega)
  have hN : 1 ≤ N := Nat.one_le_two_pow.trans h.existsMatrixDiagonal
  have : 17 ≤ N * q := by nlinarith
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have : 11 * (N * q) + 9 * (N * q ^ 4) ≤ N * q ^ 100 := by
    have : N * q ≤ N * q ^ 1 := by simp
    nb
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_empty,
    Fintype.card_prod 𝓛.matrixSubmodule_2, mul_assoc 3]
  omega
end CardSubmoduleCondition

end LocPosCondition
end
end ArithmeticProofFramework.DyadicCycleBound
