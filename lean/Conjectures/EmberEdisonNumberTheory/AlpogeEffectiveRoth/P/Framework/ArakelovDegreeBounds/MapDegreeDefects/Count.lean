module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.Index

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable (A : ArithmeticGaussianGeometry)

open Classical in
def matrixInProof_280 {ι ι' : Type} (e : Option ι' ≃ ι) (v : ι' → ℤ) : Matrix ι' ι ℤ :=
  fun j k => (e.symm k).elim (-v j) fun j' => if j = j' then 1 else 0

open Classical in
inductive SubNilIsEmptyNilCases : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → (ι → ℝ) → (ι → ℕ) → ℝ≥0∞ → ℝ → Prop
  | nil (ι : Type) [Fintype ι] [IsEmpty ι] (S a c) : SubNilIsEmptyNilCases ι S a c 0 0
  | step {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : Option ι' ≃ ι) (v : ι' → ℤ) (S : A.M.Sub ι) (a : ι → ℝ)
      (c : ι → ℕ) (X : ℝ≥0∞) (y : ℝ) :
      (∀ j, v j ≠ 0 → Real.log |(v j : ℝ)| ≤ a (e none) - a (e (some j))) →
      SubNilIsEmptyNilCases ι' (rationalImage (matrixInProof_280 e v) S) (fun j => a (e (some j)))
        (fun j => c (e (some j)) + if v j = 0 then 0 else 1) X y →
      SubNilIsEmptyNilCases ι S a c (A.globalImageDefectENNReal (matrixInProof_280 e v) S + X)
        (y + a (e none) * (FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank (rationalImage (matrixInProof_280 e v) S)) - Real.log (1 + c (e none)))

def binEntropyInProof {μ : Type} [Fintype μ] (U : μ → A.M.Sub Unit) (a : μ → ℝ) : ℝ :=
  ∑ j, (a j * FiniteMassSubmoduleSystem.rank (U j) + Real.binEntropy (FiniteMassSubmoduleSystem.rank (U j)))

variable {A} {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {a : ι → ℝ} {c : ι → ℕ} {X : ℝ≥0∞} {y : ℝ}

private theorem subringConditionMatrix [DecidableEq ι] [DecidableEq κ] (e : Option κ ≃ ι) (v : κ → ℤ) :
    SubringCondition_2.ArithmeticCondition (matrixInProof_280 e v) (SubringCondition_2.matrixInProof_419 e) (SubringCondition_2.elimMatrix_4 e v) (SubringCondition_2.matrixInProof_336 e) where
  bijectiveKer := by
    ext j j'
    simp [Matrix.mul_apply, SubringCondition_2.matrixInProof_419, matrixInProof_280, Matrix.one_apply]
  hValueEqZero_4 := by
    ext j _
    simp [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option, SubringCondition_2.matrixInProof_287, SubringCondition_2.elimMatrix_4, matrixInProof_280]
  fueterPolyaConjectureStatement := by
    ext k k'
    obtain ⟨k, rfl⟩ := e.surjective k
    obtain ⟨k', rfl⟩ := e.surjective k'
    cases k <;> cases k' <;>
      simp [Matrix.mul_apply, SubringCondition_2.matrixInProof_419, SubringCondition_2.matrixInProof_287, SubringCondition_2.elimMatrix_4, SubringCondition_2.matrixInProof_336, matrixInProof_280, Matrix.one_apply]

private theorem SubNilIsEmptyNilCases.unfold (h : A.SubNilIsEmptyNilCases ι S a c X y) :
    ∃ (n : ℕ) (v : Matrix ι (Fin n) ℤ) (T : ℕ → A.M.Sub ι) (lam : Fin n → ℝ), SubringCondition_2.SubMatrixLamScoreData S a c X y v T lam := by
  induction h with
  | nil ι S a c => exact ⟨0, _, _, _, SubringCondition_2.SubMatrixLamScoreData.aevalEqZero_2 S a c⟩
  | step e v S a c X y hvImpl _ ih =>
    classical
    obtain ⟨n, w, T, lam, h⟩ := ih
    exact ⟨n + 1, _, _, _, SubringCondition_2.SubMatrixLamScoreData.logGtRec e (subringConditionMatrix e v) hvImpl h⟩

theorem SubNilIsEmptyNilCases.logBound_24 {U : ι → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.stepSubspaces) (h : A.SubNilIsEmptyNilCases ι (BinaryForms.piSubspace U) a c X y) :
    X ≠ ∞ ∧ X.toReal + y ≤ A.binEntropyInProof U a := by
  obtain ⟨n, v, T, lam, h⟩ := h.unfold
  exact h.logBound_24 hU

omit [Fintype ι] in
private theorem matrixEqSubmatrix_5 {R μ : Type} [CommRing R] (t : Matrix μ κ R) (e : ι ≃ κ) :
    t * reindexMatrix R e = t.submatrix id e := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e i) (fun k _ hk => by simp [reindexMatrix, hk.symm]) (by simp)]
  simp [reindexMatrix]

private theorem subMatrixEq_3 (e : ι ≃ κ) (S : A.M.Sub ι) : FiniteMassSubmoduleSystem.rank (reindexSubspace e S) = FiniteMassSubmoduleSystem.rank S := by
  have le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      FiniteMassSubmoduleSystem.rank (reindexSubspace e S) ≤ FiniteMassSubmoduleSystem.rank S := fun e S => by
    rw [FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (reindexMatrix ℚ e) S]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine le_antisymm (le e S) ?_
  have back : reindexSubspace e.symm (reindexSubspace e S) = S := by
    classical
    have one : reindexMatrix ℚ e.symm * reindexMatrix ℚ e = 1 := by
      rw [matrixEqSubmatrix_5]
      ext i j
      simp [reindexMatrix, Matrix.one_apply, eq_comm]
    rw [reindexSubspace, reindexSubspace, SubringCondition_2.hIdentity, one, SubringCondition_2.matrixEqS]
  simpa only [back] using le e.symm (reindexSubspace e S)

theorem SubNilIsEmptyNilCases.cardLeFactorial (h : A.SubNilIsEmptyNilCases ι S a c X y) (e : ι ≃ κ) :
    A.SubNilIsEmptyNilCases κ (reindexSubspace e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y := by
  induction h generalizing κ with
  | nil ι S a c =>
    have : IsEmpty κ := e.symm.isEmpty
    exact SubNilIsEmptyNilCases.nil κ _ _ _
  | @step ι ι' _ _ p v S a c X y hvImpl h _ =>
    have himgImpl : rationalImage (matrixInProof_280 (p.trans e) v) (ArithmeticGaussianGeometry.reindexSubspace e S) = rationalImage (matrixInProof_280 p v) S := by
      rw [rationalImage, ArithmeticGaussianGeometry.reindexSubspace, SubringCondition_2.hIdentity, matrixEqSubmatrix_5]
      congr 1
      ext j k
      simp [matrixInProof_280]
    have hUnfoldIdentity : A.globalImageDefectENNReal (matrixInProof_280 (p.trans e) v) (ArithmeticGaussianGeometry.reindexSubspace e S) = A.globalImageDefectENNReal (matrixInProof_280 p v) S :=
      tsum_congr fun ℓ => congrArg _ (submatrixIdentity_4 ℓ e (Equiv.refl ι') (matrixInProof_280 p v) S)
    have := SubNilIsEmptyNilCases.step (p.trans e) v (ArithmeticGaussianGeometry.reindexSubspace e S) (fun k => a (e.symm k)) (fun k => c (e.symm k)) X y
      (by simpa using hvImpl) (by simpa [himgImpl] using h)
    simpa [himgImpl, hUnfoldIdentity, subMatrixEq_3] using this

theorem SubNilIsEmptyNilCases.shift (h : A.SubNilIsEmptyNilCases ι S a c X y) (α : ℝ) :
    A.SubNilIsEmptyNilCases ι S (fun j => a j + α) c X (y + α * FiniteMassSubmoduleSystem.rank S) := by
  induction h with
  | nil ι S a c =>
    rw [SubringCondition_2.sIdentity_41 S ⊥, FiniteMassSubmoduleSystem.rank_bot, mul_zero, add_zero]
    exact SubNilIsEmptyNilCases.nil ι _ _ _
  | step e v S a c X y hvImpl _ ih =>
    have := SubNilIsEmptyNilCases.step e v S (fun j => a j + α) c X _ (by simpa using hvImpl) ih
    convert this using 1
    ring

private theorem logBound_31 (m n : ℕ) :
    Real.log (1 + (m + n : ℕ)) ≤ Real.log (1 + m) + Real.log (1 + n) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : (0 : ℝ) ≤ m * n := by positivity
  push_cast
  linarith

theorem SubNilIsEmptyNilCases.countImpl (h : A.SubNilIsEmptyNilCases ι S a c X y) (c' : ι → ℕ) :
    ∃ y', y - ∑ j, Real.log (1 + c' j) ≤ y' ∧ A.SubNilIsEmptyNilCases ι S a (fun j => c j + c' j) X y' := by
  induction h with
  | nil ι S a c => exact ⟨0, by simp, SubNilIsEmptyNilCases.nil ι _ _ _⟩
  | step e v S a c X y hvImpl _ ih =>
    obtain ⟨y', hy, h⟩ := ih fun j => c' (e (some j))
    refine ⟨_, ?_, SubNilIsEmptyNilCases.step e v S a (fun j => c j + c' j) X y' hvImpl (by simpa only [add_right_comm] using h)⟩
    have := logBound_31 (c (e none)) (c' (e none))
    rw [SubringCondition_2.inlEqSum_2 e]
    linarith

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
