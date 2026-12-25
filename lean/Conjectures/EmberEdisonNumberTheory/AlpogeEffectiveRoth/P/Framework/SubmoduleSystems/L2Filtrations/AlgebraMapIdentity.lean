module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.AnalyticAtIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 SubmoduleSystem SubmoduleSystem.Sub
namespace BinaryForms.OnePointHzTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem matrixNeZero_3 (s : OnePoint K) : (toZeroMatrix s).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero

theorem smulIdentity_3 (c : TopIntSmulSubData M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smulIdentity_2 (c : TopIntSmulSubData M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem natAbsIdentity_9 {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.shift a = ((n : ℝ≥0) • x).shift (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [L2Filtration.stepBoundInProof hn', L2Filtration.natAbsEqStep, L2Filtration.natAbsEqStep, L2Filtration.stepBoundInProof hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {c c' : TopIntSmulSubData M}
include hg

theorem oneSmulHzEq (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.subInProof_12 g c' = 𝔟.subInProof_12 g c :=
  𝔟.submonoidEndIsomorphicEq hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem algebraMapIdentity_29 [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : TopIntSmulSubData M) :
    (𝔟.algebraMapInProof_7 γ).subInProof_12 (toZeroMatrix s) c = 𝔟.subInProof_12 (toZeroMatrix (γ • s)) c := by
  have det : (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (matrixNeZero_3 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := depIdentityEq γ s
  have zero := (matrixIff_5 (γ • s) (γ • s)).2 rfl
  have valuationBound_4 : (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (homogeneousCoords s).1 +
      (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (homogeneousCoords s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination toZeroMatrix (γ • s) 0 0 * h₁ + toZeroMatrix (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • toZeroMatrix s 0 := by
    generalize toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at valuationBound_4
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [homogeneousCoords, toZeroMatrix] using valuationBound_4, by simp [toZeroMatrix]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [toZeroMatrix], ?_⟩)⟩
      simpa [homogeneousCoords, toZeroMatrix] using eq_neg_of_add_eq_zero_right valuationBound_4
  rw [← 𝔟.algebraMapIdentity_29 (matrixNeZero_3 _) c γ]
  exact ((𝔟.algebraMapInProof_7 γ).submonoidEndIsomorphicEq (matrixNeZero_3 s) c det ha c 0 (by simp) (by simp)).symm

end BinaryForms.OnePointHzTheory
end ArithmeticProofFramework
