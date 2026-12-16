module

public import EHP.CoefficientNormalization
public import EHP.CircleToLineGeometry
public import EHP.Symmetries

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal Pointwise ComplexConjugate

namespace EHP

theorem critical_circle_direction_norm (v : ℂ) (hv : ‖v‖ = 1) :
    ‖-I * conj v‖ = 1 := by simp only [norm_mul, norm_neg, norm_I, norm_conj, hv, one_mul]

theorem critical_circle_center (v : ℂ) : I * conj (-I * conj v) = -v := by
  simp only [map_mul, map_neg, conj_I, neg_neg, starRingEnd_self_apply,
    ← mul_assoc, I_mul_I, neg_one_mul]

theorem scaled_coefficients_eval (n : ℕ) (a : Fin n → ℂ) (s : ℝ) (hs : s ≠ 0) (z : ℂ) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval z =
      (s : ℂ) ^ n * (monicFromCoefficients n a).eval ((s : ℂ)⁻¹ * z) := by
  rw [monicFromCoefficients_scaled n s hs]
  simp only [eval_mul, eval_C, eval_comp, eval_X]

/-- Exact source scaling after subtracting a unit critical value. The
statement itself only needs that the subtracted value has modulus one. -/
theorem scaled_coefficients_inverse_circle (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    (monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹ =
        (s : ℂ) • lemniscate (monicFromCoefficients n a + C v) := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hsn : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n hsc
  have ht : (s ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hs.ne')
  have hmem (z : ℂ) :
      (monicFromCoefficients n (scaledCoefficients n s a)).eval z ∈
        circleThroughZero (-I * conj v) (s ^ n)⁻¹ ↔
      (s : ℂ)⁻¹ * z ∈ lemniscate (monicFromCoefficients n a + C v) := by
    rw [circleThroughZero_norm_equivalence _ _ (critical_circle_direction_norm v hv) _ ht,
      scaled_coefficients_eval n a s hs.ne' z, critical_circle_center,
      ofReal_inv, ofReal_pow, ← mul_assoc, inv_mul_cancel₀ hsn, one_mul, sub_neg_eq_add]
    simp only [mem_lemniscate, eval_add, eval_C]
  change _ = (fun z : ℂ => (s : ℂ) * z) '' _
  ext z
  constructor
  · intro hz
    exact ⟨(s : ℂ)⁻¹ * z, (hmem z).mp hz,
      by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hsc, one_mul]⟩
  · rintro ⟨w, hw, rfl⟩
    apply (hmem _).mpr
    simpa only [← mul_assoc, inv_mul_cancel₀ hsc, one_mul] using hw

theorem scaled_coefficients_circle_length (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((monicFromCoefficients n (scaledCoefficients n s a)).eval ⁻¹'
      circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
        ENNReal.ofReal s * length (monicFromCoefficients n a + C v) := by
  rw [scaled_coefficients_inverse_circle n a s hs v hv,
    Measure.hausdorffMeasure_smul₀ zero_le_one (ofReal_ne_zero.mpr hs.ne')]
  simp only [NNReal.rpow_one]
  change (‖(s : ℂ)‖₊ : ℝ≥0∞) * length (monicFromCoefficients n a + C v) = _
  congr 1
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, norm_real, Real.norm_eq_abs, abs_of_pos hs]

theorem scaled_power_circle_length (n : ℕ) (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) (v : ℂ) (hv : ‖v‖ = 1) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero (-I * conj v) (s ^ n)⁻¹) =
      ENNReal.ofReal s * length (model n) := by
  have H := scaled_coefficients_circle_length n 0 s hs v hv
  have hz : scaledCoefficients n s (0 : Fin n → ℂ) = 0 := by
    ext j
    simp [scaledCoefficients]
  have hp : monicFromCoefficients n (0 : Fin n → ℂ) = X ^ n :=
    (monicFromCoefficients_eq_power_iff n 0).mpr rfl
  rw [hz, hp] at H
  have hl : length (X ^ n + C v) = length (model n) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, map_neg, sub_neg_eq_add] using
      length_extremalPolynomial n hn 0 (-v) (by simpa only [norm_neg] using hv)
  simpa only [eval_pow, eval_X, hl] using H

end EHP
