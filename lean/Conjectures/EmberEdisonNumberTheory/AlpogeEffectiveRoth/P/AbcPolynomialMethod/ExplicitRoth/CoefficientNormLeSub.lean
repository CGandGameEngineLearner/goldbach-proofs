import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.MvPolynomialPolynomial2

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

theorem mvPolynomialCoefficientNorm {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| ≤
      (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y ≠ 0 :=
      OneLeAbsCastAbsTheory.mvPolynomialNeZero_10 hfd hd hirr x y hy.ne'
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← OneLeAbsCastAbsTheory.mvPolynomialEqCoefficientNorm d f]
    apply OneLeAbsCastAbsTheory.oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hCastRingHomIdentity_3 : (f.map (Int.castRingHom ℝ)).eval α = 0 := by
    rw [Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hα
  have eNNRealOfReal_10 : |α| ≤ coefficientNorm f := OneLeAbsCastAbsTheory.coefficientNormBound hfd (by omega) rEqZero hL1Impl hCastRingHomIdentity_3
  have hrR : |(x : ℝ) / y| ≤ coefficientNorm f + 1 := by
    have h := abs_add_le α ((x : ℝ) / y - α)
    rw [show α + ((x : ℝ) / y - α) = x / y by ring, abs_sub_comm] at h
    linarith
  have hlip := OneLeAbsCastAbsTheory.castRingHomEval hfd
      (by linarith : (1 : ℝ) ≤ coefficientNorm f + 1) hrR (by linarith : |α| ≤ coefficientNorm f
      + 1)
  rw [hCastRingHomIdentity_3, sub_zero, abs_sub_comm ((x : ℝ) / y) α] at hlip
  have hvImpl := OneLeAbsCastAbsTheory.mvPolynomialEqCastRingHom_2 (K := ℝ) hfd.le x y hY.ne'
  rw [hvImpl, abs_mul, abs_pow, abs_of_pos hY]
  exact mul_le_mul_of_nonneg_left hlip (pow_nonneg hY.le _)

theorem coefficientNormLeSub {d : ℕ} {f : Polynomial ℤ} (hfd : f.natDegree = d) (hd : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) {α : ℝ} (hα : Polynomial.aeval α f = 0) {x y :
        ℤ}
    (hy : 0 < y) (h1 : |α - x / y| ≤ 1) :
    1 / ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) ≤ |α - x / y| := by
  have hY : (0 : ℝ) < y := by exact_mod_cast hy
  have hF0 : optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y ≠ 0 :=
      OneLeAbsCastAbsTheory.mvPolynomialNeZero_10 hfd hd hirr x y hy.ne'
  have hL1Impl : 1 ≤ coefficientNorm f := by
    rw [← OneLeAbsCastAbsTheory.mvPolynomialEqCoefficientNorm d f]
    apply OneLeAbsCastAbsTheory.oneBound_28
    intro h
    apply hF0
    rw [h]
    simp [optionEquivLeftEqAeval_2]
  have hDPos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hCoefficientNormEqMulPos : 0 < (d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d := by
    have : (0 : ℝ) < coefficientNorm f + 1 := by linarith
    have : (0 : ℝ) < coefficientNorm f := by linarith
    positivity
  have honeImpl : (1 : ℝ) ≤ |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| := by
    have := Int.one_le_abs hF0
    rw [← Int.cast_abs]
    exact_mod_cast this
  rw [div_le_iff₀ hCoefficientNormEqMulPos]
  calc (1 : ℝ) ≤ |((optionEquivLeftEqAeval_2 (OneLeAbsCastAbsTheory.mvPolynomialInProof_191 d f) x y : ℤ) : ℝ)| := honeImpl
    _ ≤ (y : ℝ) ^ d * (d * coefficientNorm f * (coefficientNorm f + 1) ^ d * |α - x / y|) :=
        mvPolynomialCoefficientNorm hfd hd hirr hα hy h1
    _ = |α - x / y| * ((d : ℝ) * coefficientNorm f * (coefficientNorm f + 1) ^ d * (y : ℝ) ^ d) := by ring

end ExplicitBounds.RothTheorem
