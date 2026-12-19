module

public import EHP.ExteriorRootSpeed

@[expose] public section

noncomputable section

open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators

namespace EHP

theorem inverseSpeed_eq_indicator_sum (p : ℂ[X]) (w : ℂ) :
    inverseSpeed p w = ∑' z : ℂ,
      if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold inverseSpeed
  simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
    (tsum_subtype (p.eval ⁻¹' {w}) (fun z : ℂ => (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹))

/-- Squaring the target map combines the complete positive and negative
fibres. This identity retains all inverse branches. -/
theorem inverseSpeed_square (p : ℂ[X]) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (p^2) (w^2) =
      (ENNReal.ofReal (2*‖w‖))⁻¹ * (inverseSpeed p w + inverseSpeed p (-w)) := by
  classical
  have hneq : w ≠ -w := by
    intro h
    have hz : (2 : ℂ)*w = 0 := by linear_combination h
    exact hw ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hterm (z : ℂ) :
      (if (p^2).eval z = w^2 then (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) =
        (ENNReal.ofReal (2*‖w‖))⁻¹ *
          ((if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) +
           (if p.eval z = -w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0)) := by
    have hder : (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (2*‖p.eval z‖) * (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
      simp only [derivative_sq, eval_mul, eval_C, nnNorm_mul, ENNReal.coe_mul]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      simp only [coe_nnNorm, norm_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hpos : p.eval z = w
    · have hneg : p.eval z ≠ -w := fun h => hneq (hpos.symm.trans h)
      simp only [eval_pow, hpos, ite_true, hneq, ite_false, add_zero]
      rw [hder, hpos, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
        (Or.inl ENNReal.ofReal_ne_top)]
    · by_cases hneg : p.eval z = -w
      · have hpow : (p^2).eval z = w^2 := by simp [hneg]
        simp only [hpow, ite_true, hneg, hneq.symm, ite_false, zero_add]
        rw [hder, hneg, norm_neg, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
          (Or.inl ENNReal.ofReal_ne_top)]
      · have hpow : (p^2).eval z ≠ w^2 := by
          intro he
          have he' : (p.eval z)^2 = w^2 := by simpa only [eval_pow] using he
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with hh | hh
          · exact hpos hh
          · exact hneg hh
        simp only [hpow, hpos, hneg, ite_false, zero_add, mul_zero]
  simp only [inverseSpeed_eq_indicator_sum, hterm, ENNReal.tsum_mul_left, tsum_add]

theorem square_critical_values_bound (p : ℂ[X])
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∀ ζ, IsCriticalPoint (p^2) ζ → ‖(p^2).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  change (p^2).derivative.eval ζ = 0 at hζ
  simp only [derivative_sq, eval_mul, eval_C, mul_eq_zero] at hζ
  rcases hζ with (h | h) | h
  · norm_num at h
  · simp [h]
  · rw [eval_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hcv ζ h)

theorem homogenized_square_eq (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (p^2)) t y =
      (bivariateEval (homogenizedPolynomial p) t y)^2 := by
  rw [homogenizedPolynomial_eval, homogenizedPolynomial_eval, pow_scaleRoots_of_isReduced, eval_pow]

end EHP
