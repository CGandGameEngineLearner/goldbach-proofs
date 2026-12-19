module

public import EHP.Deformation.BoundedTargetLimit
public import EHP.PowerMovedLength

@[expose] public section

noncomputable section

open Complex Polynomial Metric Set MeasureTheory
open scoped Topology ENNReal

namespace EHP

/-- The bounded-interval contribution to the short-arc comparison, for
actual geometric lengths. The error combines polynomial growth with
the exact change in the power-model density. -/
theorem bounded_interval_relative_length_comparison (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (T τ : ℝ) (hT : 1 < T) (hτ : 0 ≤ τ) (hsmall : τ * T < 1) :
    ((μH[1] ((F ((τ : ℂ) * I)).eval ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹'
        (mobius ((τ : ℂ) * I) '' (Complex.ofReal '' Icc (-T) T)))).toReal) -
    ((μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal -
      (μH[1] ((fun z : ℂ => z ^ n) ⁻¹' (Complex.ofReal '' Icc (-T) T))).toReal) ≤
      seriesPerturbationFactor (τ * T) *
        (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) +
      (1 + (n : ℝ)⁻¹) * τ ^ 2 * T ^ (2 + (n : ℝ)⁻¹) / (2 + (n : ℝ)⁻¹) := by
  have hnorm : ‖(τ : ℂ) * I‖ = τ := by simp [abs_of_nonneg hτ]
  have hbound := bounded_real_target_growth_limit n hn F hF hder hcv T hT
    ((τ : ℂ) * I) (by simpa only [hnorm] using hsmall)
  rw [hnorm] at hbound
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hd0 : 0 < (F 0).natDegree := by rw [(hF 0 h0).2.1]; omega
  have hfinite := (inverse_line_segment_length_lt_top (F 0) hd0 (-T) T).ne
  have hx : (n : ℝ)⁻¹ < 1 := by
    have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact (inv_lt_one₀ (by linarith)).mpr hnR
  have herror : 0 ≤ seriesPerturbationFactor (τ * T) *
      (mobiusUniversalBound n * (T / 2) ^ ((n : ℝ)⁻¹) / (1 - (n : ℝ)⁻¹)) :=
    mul_nonneg (seriesPerturbationFactor_nonneg _ (mul_nonneg hτ (by linarith)))
      (div_nonneg (mul_nonneg (mobiusUniversalBound_nonneg n hn)
        (Real.rpow_nonneg (by linarith) _)) (by linarith))
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfinite, ENNReal.ofReal_ne_top⟩) hbound
  rw [ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal herror] at H
  have Hmodel := power_moved_symmetric_length_loss_bound n hn τ T (by linarith)
  linarith

end EHP
