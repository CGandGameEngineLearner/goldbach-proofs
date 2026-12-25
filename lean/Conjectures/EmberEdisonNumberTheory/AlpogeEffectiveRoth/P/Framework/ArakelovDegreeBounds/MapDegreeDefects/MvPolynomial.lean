module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.AddNeTopNeTopOfLeNeTop
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.SumSumSumCommFlat

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry}

structure SubWordMatrixWordData (A : ArithmeticGaussianGeometry) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.IsStepGenerated S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.stepSubspaces
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  hElimIdentity : reindexSubspace e (directSumSubspace (directSumSubspace (firstProjection (rationalImage g S)) (flat (rationalImage g S))) (BinaryForms.piSubspace U)) = directSumSubspace S T

namespace SubWordMatrixWordData
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : SubWordMatrixWordData A ι κ₁ κ₂ μ θ)
def mvPolynomialInProof_4 : ℝ := A.globalImageDefect c.g c.S + A.globalImageDefect (projLeftMatrix κ₁ κ₂) (rationalImage c.g c.S) - FiniteMassSubmoduleSystem.rank c.S * c.r - logRowSupportCost c.g -
  ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j))
theorem inlBound (q N : ℕ) {α s : ℝ} (h : A.SubSupportMonomialCondition (existsMatrixDiagonal N c.S) (α - c.r) s) :
    A.SubSupportMonomialCondition (existsMatrixDiagonal (N * (q + 1)) c.S) α
      ((α - c.r) * (N * FiniteMassSubmoduleSystem.rank c.S) + q * (s - N * ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j))) +
        (q + 1) * N * (A.globalImageDefect c.g c.S + A.globalImageDefect (projLeftMatrix κ₁ κ₂) (rationalImage c.g c.S) - logRowSupportCost c.g)) := by
  have hw : A.IsStepGenerated (rationalImage c.g c.S) := subInProof_16 _ c.word
  have hl := (FinSubfieldOverData.flatIdentity_3 (rationalImage c.g c.S)).trans (FinSubfieldOverData.evalDistinctIdentity_2 c.inj c.S)
  have hmid := FinSubfieldOverData.binEntropyInProof_2 c.steps ⟨c.e, c.hElimIdentity⟩ hl N h
  rw [← FinSubfieldOverData.flatIdentity_6, ← FinSubfieldOverData.elimIdentity_29] at hmid
  have hWord := FinSubfieldOverData.emptySubsemiringDep (FinSubfieldOverData.blockDiagonalApply N hw) hmid q
  rw [FinSubfieldOverData.matrixIdentity_360 N hw, ← (FinSubfieldOverData.subsemiringDep_12 N _).relIdentity_11, FinSubfieldOverData.mulIdentity_209, FinSubfieldOverData.evalDistinctIdentity_2 c.inj] at hWord
  have e := ((FinSubfieldOverData.subsemiringDep_12 N (rationalImage c.g c.S)).symm.existsMatrixDiagonal (q + 1)).trans (FinSubfieldOverData.subsemiringDep_17 _ _ _)
  refine (FinSubfieldOverData.logUniv_4 c.inj c.word c.bound _ (e.subsemiringDep_10 hWord)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem rangeIdentity_143 (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem powLeRange_2 {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL0Impl : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL0Impl]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos hL0Impl k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem pairIdentity_3 (hc : 0 ≤ c.mvPolynomialInProof_4) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.SubSupportMonomialCondition (existsMatrixDiagonal (L ^ k) c.S) α
    (α * (L ^ k * FiniteMassSubmoduleSystem.rank c.S) + c.mvPolynomialInProof_4 * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (SubSupportMonomialCondition.mulGt_3 _ α).mono (by rw [FinSubfieldOverData.mulIdentity_209]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, rangeIdentity_143]
    refine (c.inlBound q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (FiniteMassSubmoduleSystem.rank (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => FinSubfieldOverData.binEntropyNonneg _)
    unfold mvPolynomialInProof_4
    push_cast
    rw [pow_succ]
    linarith

theorem mvPolynomialNonpos : c.mvPolynomialInProof_4 ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.mvPolynomialInProof_4 := not_le.1 hpos
  obtain ⟨B, hB⟩ := existsImpSub c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.mvPolynomialInProof_4))
  have hk0Impl : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have topInProof_63 : 2 * B < k * c.mvPolynomialInProof_4 := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.pairIdentity_3 hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (powLeRange_2 hk0Impl (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end SubWordMatrixWordData

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
