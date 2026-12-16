module

public import EHP.CriticalCircleScaling
public import EHP.RegularFibers

@[expose] public section

noncomputable section

open Polynomial Complex Set Metric

namespace EHP

theorem isCentered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (v : ℂ) : IsCentered (p - C v) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    ite_eq_right (by omega : p.natDegree - 1 ≠ 0), sub_zero]
  exact hc

theorem scaled_coefficients_critical_iff (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0) (ζ : ℂ) :
    IsCriticalPoint (monicFromCoefficients n (scaledCoefficients n s a)) ((s : ℂ) * ζ) ↔
      IsCriticalPoint (monicFromCoefficients n a) ζ := by
  have hsc : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs
  simp only [IsCriticalPoint, monicFromCoefficients_scaled n s hs, derivative_C_mul,
    derivative_comp, derivative_C_mul, derivative_X, mul_one, eval_mul, eval_C,
    eval_comp, eval_X, ← mul_assoc, inv_mul_cancel₀ hsc, one_mul, mul_eq_zero,
    pow_ne_zero n hsc, inv_ne_zero hsc, false_or, or_false]

theorem scaled_coefficients_preserves_critical_zero (n : ℕ) (a : Fin n → ℂ)
    (s : ℝ) (hs : s ≠ 0)
    (hz : (0 : ℂ) ∈ criticalValues (monicFromCoefficients n a)) :
    (0 : ℂ) ∈ criticalValues (monicFromCoefficients n (scaledCoefficients n s a)) := by
  obtain ⟨ζ, hζ, he⟩ := hz
  refine ⟨(s : ℂ) * ζ, (scaled_coefficients_critical_iff n a s hs ζ).mpr hζ, ?_⟩
  change (monicFromCoefficients n (scaledCoefficients n s a)).eval ((s : ℂ) * ζ) = 0
  change (monicFromCoefficients n a).eval ζ = 0 at he
  rw [scaled_coefficients_eval n a s hs, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr hs), one_mul, he, mul_zero]

theorem sub_critical_value_bound (p : ℂ[X]) (hn : 0 < p.natDegree)
    (v : ℂ) (hv : v ∈ criticalValues p) (ζ : ℂ)
    (hζ : IsCriticalPoint (p - C v) ζ) :
    ‖(p - C v).eval ζ‖ ≤ diam (criticalValues p) := by
  have hcrit : IsCriticalPoint p ζ := by
    simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ
  have H := dist_le_diam_of_mem (criticalValues_finite p hn).isCompact.isBounded
    (show p.eval ζ ∈ criticalValues p from ⟨ζ, hcrit, rfl⟩) hv
  simpa only [dist_eq_norm, eval_sub, eval_C] using H

theorem sub_critical_value_has_zero (p : ℂ[X]) (v : ℂ) (hv : v ∈ criticalValues p) :
    (0 : ℂ) ∈ criticalValues (p - C v) := by
  obtain ⟨ζ, hζ, rfl⟩ := hv
  refine ⟨ζ, ?_, by simp only [eval_sub, eval_C, sub_self]⟩
  simpa only [IsCriticalPoint, derivative_sub, derivative_C, sub_zero] using hζ

end EHP
